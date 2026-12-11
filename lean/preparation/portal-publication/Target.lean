import Mathlib

def fubiniRankIsValid {n : ℕ} (ranking : Fin n → Fin n) : Prop :=
  ∀ i : Fin n,
    (ranking i).val = (Finset.univ.filter fun k : Fin n => ranking k < ranking i).card

def fubiniIncreases {n : ℕ} (weak : Bool) (a b : Fin n) : Prop :=
  if weak then a ≤ b else a < b

def fubiniIsRunLeader {n : ℕ} (weakRuns : Bool) (ranking : Fin n → Fin n)
    (i : Fin n) : Prop :=
  ∀ k : Fin n, k.val + 1 = i.val → ¬ fubiniIncreases weakRuns (ranking k) (ranking i)

def fubiniIsFlattened {n : ℕ} (weakRuns weakLeaders : Bool)
    (ranking : Fin n → Fin n) : Prop :=
  ∀ i k : Fin n, i < k →
    fubiniIsRunLeader weakRuns ranking i →
    fubiniIsRunLeader weakRuns ranking k →
    fubiniIncreases weakLeaders (ranking i) (ranking k)

noncomputable def fubiniCountWithOnes (n j : ℕ) (weakRuns weakLeaders : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun ranking : Fin n → Fin n =>
    fubiniRankIsValid ranking ∧ fubiniIsFlattened weakRuns weakLeaders ranking ∧
      (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card = j).card

noncomputable def fubiniGeometric (d : ℕ) (u : Polynomial ℤ) : Polynomial ℤ :=
  Finset.sum (Finset.range (d + 1)) (fun k => u ^ k)

noncomputable def fubiniKernel (d t j : ℕ) (weakRuns weakLeaders : Bool) : Polynomial ℤ :=
  let x : Polynomial ℤ := Polynomial.X
  let q := 1 + x
  let p := fubiniGeometric d x
  if weakRuns then
    if weakLeaders then
      p ^ (j * t) * Finset.prod (Finset.range t)
        (fun i => fubiniGeometric d (x * p * (p ^ i - 1)))
    else
      p ^ t * Finset.prod (Finset.range t)
        (fun i => 1 + x * p * (p ^ i - 1))
  else if weakLeaders then
    q ^ ((j - 1) * t) * Finset.prod (Finset.range t)
      (fun i => fubiniGeometric d (x * q ^ i))
  else if j = 1 then
    Finset.prod (Finset.range t) (fun i => 1 + x * q ^ (i + 1))
  else
    0

noncomputable def fubiniCountFormula (n j : ℕ) (weakRuns weakLeaders : Bool) : ℤ :=
  if 1 ≤ j ∧ j ≤ n then
    let d := n - j
    Finset.sum (Finset.range (d + 1)) (fun m =>
      Finset.sum (Finset.range (m + 1)) (fun t =>
        (-1 : ℤ) ^ (m - t) * (Nat.choose m t : ℤ) *
          (fubiniKernel d t j weakRuns weakLeaders).coeff d))
  else
    0

def wishpool_target_prop : Prop :=
  ∀ n j : ℕ, 1 ≤ n → ∀ weakRuns weakLeaders : Bool,
    (fubiniCountWithOnes n j weakRuns weakLeaders : ℤ) =
      fubiniCountFormula n j weakRuns weakLeaders
