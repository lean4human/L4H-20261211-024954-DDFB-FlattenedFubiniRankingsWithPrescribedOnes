import Mathlib
import Target

private def polyEqMod (D : ℕ) (P Q : Polynomial ℤ) : Prop :=
  ∀ k ≤ D, P.coeff k = Q.coeff k

private lemma polyEqMod_refl (D : ℕ) (P : Polynomial ℤ) : polyEqMod D P P :=
  fun _ _ => rfl

private lemma polyEqMod_symm {D : ℕ} {P Q : Polynomial ℤ} (h : polyEqMod D P Q) :
    polyEqMod D Q P :=
  fun k hk => (h k hk).symm

private lemma polyEqMod_trans {D : ℕ} {P Q R : Polynomial ℤ}
    (h1 : polyEqMod D P Q) (h2 : polyEqMod D Q R) : polyEqMod D P R :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma polyEqMod_add {D : ℕ} {P1 Q1 P2 Q2 : Polynomial ℤ}
    (h1 : polyEqMod D P1 Q1) (h2 : polyEqMod D P2 Q2) :
    polyEqMod D (P1 + P2) (Q1 + Q2) := by
  intro k hk
  simp [Polynomial.coeff_add, h1 k hk, h2 k hk]

private lemma polyEqMod_sub {D : ℕ} {P1 Q1 P2 Q2 : Polynomial ℤ}
    (h1 : polyEqMod D P1 Q1) (h2 : polyEqMod D P2 Q2) :
    polyEqMod D (P1 - P2) (Q1 - Q2) := by
  intro k hk
  simp [Polynomial.coeff_sub, h1 k hk, h2 k hk]

private lemma polyEqMod_mul {D : ℕ} {P1 Q1 P2 Q2 : Polynomial ℤ}
    (h1 : polyEqMod D P1 Q1) (h2 : polyEqMod D P2 Q2) :
    polyEqMod D (P1 * P2) (Q1 * Q2) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P1.coeff i * P2.coeff j)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q1.coeff i * Q2.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h1 i (by omega), h2 (k - i) (by omega)]

private lemma polyEqMod_pow {D : ℕ} {P Q : Polynomial ℤ} (h : polyEqMod D P Q) (m : ℕ) :
    polyEqMod D (P ^ m) (Q ^ m) := by
  induction m with
  | zero => simp [polyEqMod_refl]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact polyEqMod_mul ih h

private lemma polyEqMod_of_coeff_zero_pow {D : ℕ} {u : Polynomial ℤ} (hu : u.coeff 0 = 0) :
    polyEqMod D (u ^ (D + 1)) 0 := by
  have hdvd : Polynomial.X ∣ u := Polynomial.X_dvd_iff.mpr hu
  rcases hdvd with ⟨v, rfl⟩
  intro k hk
  rw [mul_pow, Polynomial.coeff_zero]
  rw [Polynomial.coeff_X_pow_mul']
  simp [show ¬ (D + 1 ≤ k) by omega]

private lemma polyEqMod_geom_mul {D : ℕ} {u : Polynomial ℤ} (hu : u.coeff 0 = 0) :
    polyEqMod D ((1 - u) * fubiniGeometric D u) 1 := by
  have h1 : (1 - u) * fubiniGeometric D u = 1 - u ^ (D + 1) := by
    unfold fubiniGeometric
    have := mul_geom_sum (R := Polynomial ℤ) u (D + 1)
    have h2 : (1 - u) * ∑ k ∈ Finset.range (D + 1), u ^ k =
        -((u - 1) * ∑ k ∈ Finset.range (D + 1), u ^ k) := by ring
    rw [h2, this]
    ring
  rw [h1]
  have h0 := polyEqMod_of_coeff_zero_pow (D := D) hu
  have := polyEqMod_sub (polyEqMod_refl D 1) h0
  simpa using this

private lemma polyEqMod_eq_geom {D : ℕ} {u C R : Polynomial ℤ}
    (hu : u.coeff 0 = 0) (hC : polyEqMod D ((1 - u) * C) R) :
    polyEqMod D C (fubiniGeometric D u * R) := by
  have hg := polyEqMod_geom_mul (D := D) hu
  have h1 : polyEqMod D C (1 * C) := by simpa using polyEqMod_refl D C
  have h2 : polyEqMod D (1 * C) (((1 - u) * fubiniGeometric D u) * C) :=
    polyEqMod_mul (polyEqMod_symm hg) (polyEqMod_refl D C)
  have h3 : ((1 - u) * fubiniGeometric D u) * C = fubiniGeometric D u * ((1 - u) * C) := by ring
  have h4 : polyEqMod D (fubiniGeometric D u * ((1 - u) * C)) (fubiniGeometric D u * R) :=
    polyEqMod_mul (polyEqMod_refl D _) hC
  exact polyEqMod_trans (polyEqMod_trans h1 h2) (h3 ▸ h4)

private lemma polyEqMod_ft_step (D t : ℕ) :
    let x : Polynomial ℤ := Polynomial.X
    let q := 1 + x
    let G := fubiniGeometric D (x * q ^ t)
    polyEqMod D (q + (q ^ (t + 1) - 1) * x * G) G := by
  intro x q G
  have hu : (x * q ^ t).coeff 0 = 0 := by
    simp [x]
  have hdiff : (q + (q ^ (t + 1) - 1) * x * G) - G =
      q * (1 - (1 - x * q ^ t) * G) := by
    simp only [q]
    ring
  have hg := polyEqMod_geom_mul (D := D) hu
  have h0 : polyEqMod D (q * (1 - (1 - x * q ^ t) * G)) 0 := by
    have h1 := polyEqMod_sub (polyEqMod_refl D 1) hg
    have h2 := polyEqMod_mul (polyEqMod_refl D q) h1
    simpa using h2
  intro k hk
  have hk0 := h0 k hk
  rw [← hdiff, Polynomial.coeff_sub, Polynomial.coeff_zero] at hk0
  omega

private noncomputable def genPoly (D : ℕ) (c : ℕ → ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (c k : ℤ) * Polynomial.X ^ k

private lemma genPoly_coeff (D : ℕ) (c : ℕ → ℕ) (k : ℕ) (hk : k ≤ D) :
    (genPoly D c).coeff k = (c k : ℤ) := by
  unfold genPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_X_pow]
  · intro b _ hb
    simp [Polynomial.coeff_X_pow, hb.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma genPoly_mul_of_conv (D : ℕ) (a b c : ℕ → ℕ)
    (h : ∀ k ≤ D, c k = ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) :
    polyEqMod D (genPoly D c) (genPoly D a * genPoly D b) := by
  intro k hk
  rw [genPoly_coeff D c k hk, h k hk, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (genPoly D a).coeff i * (genPoly D b).coeff j)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [genPoly_coeff D a i (by omega), genPoly_coeff D b (k - i) (by omega)]

private lemma genPoly_add (D : ℕ) (a b c : ℕ → ℕ)
    (h : ∀ k ≤ D, c k = a k + b k) :
    polyEqMod D (genPoly D c) (genPoly D a + genPoly D b) := by
  intro k hk
  rw [Polynomial.coeff_add, genPoly_coeff D c k hk, genPoly_coeff D a k hk, genPoly_coeff D b k hk, h k hk]
  push_cast
  rfl

private lemma genPoly_const_one (D : ℕ) :
    polyEqMod D (genPoly D (fun _ => 1)) (fubiniGeometric D Polynomial.X) := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  unfold fubiniGeometric
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_X_pow]
  · intro b _ hb
    simp [Polynomial.coeff_X_pow, hb.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma genPoly_pos_one (D : ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 0 then 0 else 1))
      (Polynomial.X * fubiniGeometric D Polynomial.X) := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_one]
    rw [Polynomial.coeff_X_mul]
    have h := genPoly_const_one D m (by omega)
    rw [genPoly_coeff D _ m (by omega)] at h
    simpa using h

private lemma genPoly_zero_one (D : ℕ) :
    polyEqMod D (genPoly D (fun k => if k ≤ 1 then 1 else 0)) (1 + Polynomial.X) := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [Polynomial.coeff_one, Polynomial.coeff_X]
    | succ m' =>
      simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma genPoly_delta_zero (D : ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 0 then 1 else 0)) 1 := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  cases k with
  | zero => simp
  | succ m => simp [Polynomial.coeff_one]

private lemma genPoly_delta_one (D : ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 1 then 1 else 0)) Polynomial.X := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m' => simp [Polynomial.coeff_X]

-- Order-preserving definitions on Nat and List Nat

private def natInc (weak : Bool) (a b : ℕ) : Prop :=
  if weak then a ≤ b else a < b

private instance (weak : Bool) (a b : ℕ) : Decidable (natInc weak a b) := by
  unfold natInc
  infer_instance

private lemma natInc_trans {weak : Bool} {a b c : ℕ}
    (h1 : natInc weak a b) (h2 : natInc weak b c) : natInc weak a c := by
  cases weak <;> simp only [natInc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega

private lemma pairwise_natInc_cons_cons {weak : Bool} {a b : ℕ} {t : List ℕ} :
    (a :: b :: t).Pairwise (natInc weak) ↔
      natInc weak a b ∧ (b :: t).Pairwise (natInc weak) := by
  constructor
  · intro h
    rw [List.pairwise_cons] at h
    exact ⟨h.1 b (by simp), h.2⟩
  · rintro ⟨hab, hbt⟩
    rw [List.pairwise_cons]
    refine ⟨?_, hbt⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact natInc_trans hab ((List.pairwise_cons.mp hbt).1 x hxt)

private def listIsRunLeader (wr : Bool) (w : List ℕ) (i : ℕ) (hi : i < w.length) : Prop :=
  ∀ k (hk : k < w.length), k + 1 = i → ¬ natInc wr w[k] w[i]

private instance (wr : Bool) (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    Decidable (listIsRunLeader wr w i hi) := by
  unfold listIsRunLeader
  cases i with
  | zero => exact isTrue (fun k _ hk => by omega)
  | succ m =>
    have hm : m < w.length := by omega
    by_cases h : ¬ natInc wr w[m] w[m + 1]
    · exact isTrue (fun k _ hk => by
        have hkm : k = m := by omega
        subst hkm
        exact h)
    · exact isFalse (fun hAll => h (hAll m hm rfl))

private def listFlattened (wr wl : Bool) (w : List ℕ) : Prop :=
  ∀ i k (hi : i < w.length) (hk : k < w.length), i < k →
    listIsRunLeader wr w i hi → listIsRunLeader wr w k hk →
    natInc wl w[i] w[k]

private def runsBreak (wr : Bool) : List (List ℕ) → Prop
  | [] => True
  | [_] => True
  | r₁ :: r₂ :: rest =>
      (∃ h1 : r₁ ≠ [], ∃ h2 : r₂ ≠ [], ¬ natInc wr (r₁.getLast h1) (r₂.head h2)) ∧
        runsBreak wr (r₂ :: rest)

private def runHeads (R : List (List ℕ)) : List ℕ :=
  R.map fun r => match r with | a :: _ => a | [] => 0

private def validRunList (wr wl : Bool) (R : List (List ℕ)) : Prop :=
  (∀ r ∈ R, r ≠ [] ∧ r.Pairwise (natInc wr)) ∧
  runsBreak wr R ∧
  (runHeads R).Pairwise (natInc wl)

private def splitRuns (wr : Bool) : List ℕ → List (List ℕ)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
      match splitRuns wr (b :: rest) with
      | [] => [[a]]
      | r :: rs =>
          if natInc wr a b then (a :: r) :: rs else [a] :: r :: rs

private lemma splitRuns_cons_shape (wr : Bool) (a : ℕ) (t : List ℕ) :
    ∃ r rs, splitRuns wr (a :: t) = (a :: r) :: rs := by
  induction t generalizing a with
  | nil =>
    exact ⟨[], [], rfl⟩
  | cons b rest ih =>
    rcases ih b with ⟨r, rs, hrs⟩
    unfold splitRuns
    rw [hrs]
    by_cases h : natInc wr a b
    · exact ⟨b :: r, rs, by simp [h]⟩
    · exact ⟨[], (b :: r) :: rs, by simp [h]⟩

private lemma splitRuns_flatten (wr : Bool) (w : List ℕ) :
    (splitRuns wr w).flatten = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      rcases splitRuns_cons_shape wr b rest with ⟨r, rs, hrs⟩
      have hflat : ((b :: r) :: rs).flatten = b :: rest := by
        rw [← hrs]
        exact ih
      unfold splitRuns
      rw [hrs]
      by_cases h : natInc wr a b
      · simp only [h, ↓reduceIte, List.flatten_cons] at hflat ⊢
        simpa using congrArg (a :: ·) hflat
      · simp only [h, ↓reduceIte, List.flatten_cons, List.singleton_append] at hflat ⊢
        simpa using congrArg (a :: ·) hflat

private lemma splitRuns_mem (wr : Bool) (w : List ℕ) :
    ∀ r ∈ splitRuns wr w, r ≠ [] ∧ r.Pairwise (natInc wr) := by
  induction w with
  | nil => simp [splitRuns]
  | cons a t ih =>
    cases t with
    | nil => simp [splitRuns]
    | cons b rest =>
      rcases splitRuns_cons_shape wr b rest with ⟨r, rs, hrs⟩
      rw [hrs] at ih
      unfold splitRuns
      rw [hrs]
      by_cases h : natInc wr a b
      · simp only [h, ↓reduceIte]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrs
        · refine ⟨List.cons_ne_nil _ _, ?_⟩
          exact pairwise_natInc_cons_cons.mpr ⟨h, (ih (b :: r) (by simp)).2⟩
        · exact ih x (by simp [hxrs])
      · simp only [h, ↓reduceIte]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrs
        · simp
        · exact ih x hxrs

private lemma splitRuns_breaks (wr : Bool) (w : List ℕ) :
    runsBreak wr (splitRuns wr w) := by
  induction w with
  | nil => simp [splitRuns, runsBreak]
  | cons a t ih =>
    cases t with
    | nil => simp [splitRuns, runsBreak]
    | cons b rest =>
      rcases splitRuns_cons_shape wr b rest with ⟨r, rs, hrs⟩
      rw [hrs] at ih
      unfold splitRuns
      rw [hrs]
      by_cases h : natInc wr a b
      · simp only [h, ↓reduceIte]
        cases rs with
        | nil => simp [runsBreak]
        | cons r2 rs' =>
          simp only [runsBreak] at ih ⊢
          refine ⟨?_, ih.2⟩
          rcases ih.1 with ⟨h1, h2, hbrk⟩
          refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
          simpa [List.getLast_cons h1] using hbrk
      · simp only [h, ↓reduceIte, runsBreak]
        exact ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simpa using h⟩, ih⟩

private lemma splitRuns_of_valid (wr : Bool) (R : List (List ℕ))
    (hmem : ∀ r ∈ R, r ≠ [] ∧ r.Pairwise (natInc wr))
    (hbrk : runsBreak wr R) :
    splitRuns wr R.flatten = R := by
  induction R with
  | nil => rfl
  | cons r R' ih =>
    rcases hmem r (by simp) with ⟨hrne, hrpw⟩
    cases r with
    | nil => exact absurd rfl hrne
    | cons a t =>
      induction t generalizing a with
      | nil =>
        cases R' with
        | nil => rfl
        | cons r2 R'' =>
          rcases hmem r2 (by simp) with ⟨hr2ne, _⟩
          cases r2 with
          | nil => exact absurd rfl hr2ne
          | cons b t2 =>
            have hih : splitRuns wr ((b :: t2) :: R'').flatten = (b :: t2) :: R'' :=
              ih (fun x hx => hmem x (by simp [hx])) hbrk.2
            have hab : ¬ natInc wr a b := by
              rcases hbrk.1 with ⟨_, _, hnb⟩
              simpa using hnb
            simp only [List.flatten_cons, List.cons_append, List.nil_append] at hih ⊢
            unfold splitRuns
            rw [hih]
            simp [hab]
      | cons b t' iht =>
        have hbt : (b :: t') ≠ [] := List.cons_ne_nil _ _
        have hpw' := pairwise_natInc_cons_cons.mp hrpw
        have hbrk' : runsBreak wr ((b :: t') :: R') := by
          cases R' with
          | nil => simp [runsBreak]
          | cons r2 R'' =>
            simp only [runsBreak] at hbrk ⊢
            refine ⟨?_, hbrk.2⟩
            rcases hbrk.1 with ⟨_, h2, hnb⟩
            refine ⟨hbt, h2, ?_⟩
            simpa [List.getLast_cons hbt] using hnb
        have hmem' : ∀ x ∈ (b :: t') :: R', x ≠ [] ∧ x.Pairwise (natInc wr) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hbt, hpw'.2⟩
          · exact hmem x (by simp [hx'])
        have hih := iht b hmem' hbrk' hbt hpw'.2
        simp only [List.flatten_cons, List.cons_append] at hih ⊢
        unfold splitRuns
        rw [hih]
        simp [hpw'.1]

private lemma leaderValues_eq_runHeads (wr : Bool) (w : List ℕ) :
    ((List.finRange w.length).filter (fun i => decide (listIsRunLeader wr w i.val i.isLt))).map
      (fun i => w[i.val]) = runHeads (splitRuns wr w) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil =>
      simp [splitRuns, runHeads, List.finRange_succ, listIsRunLeader]
    | cons b rest =>
      rcases splitRuns_cons_shape wr b rest with ⟨r, rs, hrs⟩
      rw [hrs] at ih
      have h0 : listIsRunLeader wr (a :: b :: rest) 0 (by simp) := by
        intro k _ hk; omega
      have hfr_b : List.finRange (b :: rest).length =
          ⟨0, by simp⟩ :: (List.finRange rest.length).map Fin.succ := by
        simpa using List.finRange_succ (n := rest.length)
      have htail_eq :
          ((List.finRange (b :: rest).length).filter
            (fun i => decide (listIsRunLeader wr (a :: b :: rest) (i.val + 1) (by
              simp only [List.length_cons]; omega)))).map
            (fun i => (b :: rest)[i.val]) =
          if natInc wr a b then runHeads rs else b :: runHeads rs := by
        have hstep : ∀ i : Fin (b :: rest).length,
            listIsRunLeader wr (a :: b :: rest) (i.val + 1) (by
              simp only [List.length_cons]; omega) ↔
            (if i.val = 0 then ¬ natInc wr a b else listIsRunLeader wr (b :: rest) i.val i.isLt) := by
          rintro ⟨iv, hiv⟩
          cases iv with
          | zero =>
            simp only [↓reduceIte]
            constructor
            · intro h
              exact h 0 (by simp) rfl
            · intro h k _ hk
              have hk0 : k = 0 := by omega
              subst hk0
              simpa using h
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            constructor
            · intro h k hk hkm
              have h' := h (k + 1) (by show k + 1 < (b :: rest).length + 1; omega) (by omega)
              simpa using h'
            · intro h k hk hkm
              cases k with
              | zero => omega
              | succ k' =>
                have h' := h k' (by omega) (by omega)
                simpa using h'
        rw [hfr_b]
        simp only [List.filter_cons]
        have hsucc_eq :
            ((List.finRange rest.length).map Fin.succ).filter
              (fun i => decide (listIsRunLeader wr (a :: b :: rest) (i.val + 1) (by
                simp only [List.length_cons]; omega))) =
            ((List.finRange rest.length).map Fin.succ).filter
              (fun i => decide (listIsRunLeader wr (b :: rest) i.val i.isLt)) := by
          refine List.filter_congr fun i hi => ?_
          have hne : i.val ≠ 0 := by
            rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            simp
          simp [hstep i, hne]
        have hih_split :
            (((List.finRange rest.length).map Fin.succ).filter
              (fun i => decide (listIsRunLeader wr (b :: rest) i.val i.isLt))).map
              (fun i => (b :: rest)[i.val]) = runHeads rs := by
          rw [hfr_b] at ih
          have hb0 : listIsRunLeader wr (b :: rest) 0 (by simp) := by
            intro k _ hk; omega
          simp only [List.filter_cons, hb0, decide_true, ↓reduceIte,
            List.map_cons, List.getElem_cons_zero, runHeads] at ih
          exact (List.cons.inj ih).2
        have hfirst : listIsRunLeader wr (a :: b :: rest) 1 (by simp) ↔ ¬ natInc wr a b := by
          simpa using hstep ⟨0, by simp⟩
        by_cases hab : natInc wr a b
        · have hf : ¬ listIsRunLeader wr (a :: b :: rest) 1 (by simp) := by
            rw [hfirst]; exact not_not.mpr hab
          simp only [hab, ↓reduceIte, hf, decide_false, Bool.false_eq_true]
          exact (congrArg (List.map fun i : Fin (b :: rest).length => (b :: rest)[i.val]) hsucc_eq).trans hih_split
        · have hf : listIsRunLeader wr (a :: b :: rest) 1 (by simp) := by
            rw [hfirst]; exact hab
          simp only [hab, ↓reduceIte, hf, decide_true, List.map_cons, List.getElem_cons_zero]
          exact congrArg (b :: ·) ((congrArg (List.map fun i : Fin (b :: rest).length => (b :: rest)[i.val]) hsucc_eq).trans hih_split)
      rw [show List.finRange (a :: b :: rest).length =
          ⟨0, by simp⟩ :: (List.finRange (b :: rest).length).map Fin.succ from by
        simpa using List.finRange_succ (n := (b :: rest).length)]
      simp only [List.filter_cons, h0, decide_true, ↓reduceIte,
        List.map_cons, List.getElem_cons_zero, List.filter_map, List.map_map]
      have hmap :
          (((List.finRange (b :: rest).length).filter
            ((fun i : Fin (a :: b :: rest).length =>
              decide (listIsRunLeader wr (a :: b :: rest) i.val i.isLt)) ∘ Fin.succ)).map
            ((fun i : Fin (a :: b :: rest).length => (a :: b :: rest)[i.val]) ∘ Fin.succ)) =
          ((List.finRange (b :: rest).length).filter
            (fun i => decide (listIsRunLeader wr (a :: b :: rest) (i.val + 1) (by
              simp only [List.length_cons]; omega)))).map
            (fun i => (b :: rest)[i.val]) := by
        rfl
      rw [hmap, htail_eq]
      unfold splitRuns
      rw [hrs]
      by_cases hab : natInc wr a b <;> simp [hab, runHeads]

private lemma listFlattened_iff_runHeads_pairwise (wr wl : Bool) (w : List ℕ) :
    listFlattened wr wl w ↔ (runHeads (splitRuns wr w)).Pairwise (natInc wl) := by
  rw [← leaderValues_eq_runHeads]
  rw [List.pairwise_map]
  constructor
  · intro h
    have hfr : (List.finRange w.length).Pairwise (· < ·) := List.pairwise_lt_finRange w.length
    have hflt := hfr.filter (fun i => decide (listIsRunLeader wr w i.val i.isLt))
    refine List.Pairwise.imp_of_mem ?_ hflt
    intro i j hi hj hij
    rw [List.mem_filter] at hi hj
    exact h i.val j.val i.isLt j.isLt hij (of_decide_eq_true hi.2) (of_decide_eq_true hj.2)
  · intro h i k hi hk hik hli hlk
    have hmem : ∀ a b, a ∈ (List.finRange w.length).filter
        (fun x => decide (listIsRunLeader wr w x.val x.isLt)) →
        b ∈ (List.finRange w.length).filter
        (fun x => decide (listIsRunLeader wr w x.val x.isLt)) →
        a < b → natInc wl w[a.val] w[b.val] := by
      have hidx := List.pairwise_iff_getElem.mp h
      intro a b ha hb hab
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hb
      have hlt : ia < ib := by
        have hord := (List.pairwise_lt_finRange w.length).filter
          (fun x => decide (listIsRunLeader wr w x.val x.isLt))
        have hord_idx := List.pairwise_iff_getElem.mp hord
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [haeq] at hbeq; exact lt_irrefl _ (hbeq ▸ hab)
        · have := hord_idx ib ia hib hia hgt
          rw [hbeq, haeq] at this
          exact lt_asymm hab this
      have := hidx ia ib hia hib hlt
      simpa [haeq, hbeq] using this
    exact hmem ⟨i, hi⟩ ⟨k, hk⟩
      (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hli⟩)
      (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlk⟩)
      hik

private lemma listFlattened_iff_validRunList (wr wl : Bool) (w : List ℕ) :
    listFlattened wr wl w ↔ validRunList wr wl (splitRuns wr w) := by
  rw [listFlattened_iff_runHeads_pairwise]
  exact ⟨fun h => ⟨splitRuns_mem wr w, splitRuns_breaks wr w, h⟩, fun h => h.2.2⟩

-- Finsets of words and increasing words

private noncomputable def wordsOfLen (len t : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Fin len → Fin (t + 1))).image
    (fun f => List.ofFn (fun i => (f i).val))

private lemma mem_wordsOfLen {len t : ℕ} {w : List ℕ} :
    w ∈ wordsOfLen len t ↔ w.length = len ∧ ∀ x ∈ w, x ≤ t := by
  unfold wordsOfLen
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    omega
  · rintro ⟨hlen, hle⟩
    refine ⟨fun i => ⟨w[i.val]'(by omega), by
      have := hle w[i.val] (List.getElem_mem _)
      omega⟩, Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp

private noncomputable def incWords (wr : Bool) (t k : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLen k t).filter fun u => (∀ x ∈ u, 1 ≤ x) ∧ u.Pairwise (natInc wr)

private lemma mem_incWords {wr : Bool} {t k : ℕ} {u : List ℕ} :
    u ∈ incWords wr t k ↔
      u.length = k ∧ (∀ x ∈ u, 1 ≤ x ∧ x ≤ t) ∧ u.Pairwise (natInc wr) := by
  classical
  unfold incWords
  rw [Finset.mem_filter, mem_wordsOfLen]
  constructor
  · rintro ⟨⟨hl, hle⟩, hge, hpw⟩
    exact ⟨hl, fun x hx => ⟨hge x hx, hle x hx⟩, hpw⟩
  · rintro ⟨hl, hbd, hpw⟩
    exact ⟨⟨hl, fun x hx => (hbd x hx).2⟩, fun x hx => (hbd x hx).1, hpw⟩

private lemma head_dropWhile_false {α : Type*} (p : α → Bool) (w : List α) (b : α) (v' : List α)
    (h : w.dropWhile p = b :: v') : p b = false := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.dropWhile_cons] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      exact ih h
    | false =>
      rw [hpa] at h
      rcases List.cons.inj h with ⟨rfl, _⟩
      exact hpa

private lemma genPoly_incWords_true (D t : ℕ) :
    polyEqMod D (genPoly D (fun k => (incWords true t k).card))
      ((fubiniGeometric D Polynomial.X) ^ t) := by
  induction t with
  | zero =>
    have h0 : ∀ k ≤ D, (incWords true 0 k).card = if k = 0 then 1 else 0 := by
      intro k _
      cases k with
      | zero =>
        have : incWords true 0 0 = {[]} := by
          ext u; cases u <;> simp [mem_incWords]
        simp [this]
      | succ m =>
        have : incWords true 0 (m + 1) = ∅ := by
          ext u
          simp only [mem_incWords, Finset.notMem_empty, iff_false, not_and]
          intro hlen hbd _
          cases u with
          | nil => simp at hlen
          | cons a _ =>
            have := hbd a (by simp)
            omega
        simp [this]
    have heq : polyEqMod D (genPoly D (fun k => (incWords true 0 k).card))
        (genPoly D (fun k => if k = 0 then 1 else 0)) := by
      intro k hk
      rw [genPoly_coeff D _ k hk, genPoly_coeff D _ k hk, h0 k hk]
    simpa using polyEqMod_trans heq (genPoly_delta_zero D)
  | succ t ih =>
    have hconv : ∀ k ≤ D, (incWords true (t + 1) k).card =
        ∑ i ∈ Finset.range (k + 1), (incWords true t i).card * 1 := by
      intro k _
      have hbi : (incWords true (t + 1) k).card =
          ((Finset.range (k + 1)).biUnion fun i =>
            (incWords true t i).image (fun u => u ++ List.replicate (k - i) (t + 1))).card := by
        congr 1
        ext w
        rw [mem_incWords, Finset.mem_biUnion]
        constructor
        · rintro ⟨hlen, hbd, hpw⟩
          let u := w.takeWhile (fun y => decide (y ≤ t))
          let v := w.dropWhile (fun y => decide (y ≤ t))
          have huv : u ++ v = w := List.takeWhile_append_dropWhile
          have hu_le : ∀ x ∈ u, x ≤ t := fun x hx =>
            of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ≤ t)) hx)
          have hv_eq : ∀ x ∈ v, x = t + 1 := by
            intro x hx
            have hx_w : x ∈ w := huv ▸ List.mem_append_right u hx
            have hle_x := (hbd x hx_w).2
            cases hv : v with
            | nil => rw [hv] at hx; simp at hx
            | cons b v' =>
              have hb_not : ¬ (b ≤ t) := by
                have := head_dropWhile_false (fun y => decide (y ≤ t)) w b v' hv
                simpa using this
              have hpw_v : (b :: v').Pairwise (natInc true) := by
                have hpw_uv : (u ++ v).Pairwise (natInc true) := huv.symm ▸ hpw
                rw [hv] at hpw_uv
                exact (List.pairwise_append.mp hpw_uv).2.1
              rw [hv] at hx
              rcases List.mem_cons.mp hx with rfl | hxv'
              · omega
              · have hbx : b ≤ x := (List.pairwise_cons.mp hpw_v).1 x hxv'
                omega
          have hv_rep : v = List.replicate v.length (t + 1) :=
            List.eq_replicate_iff.mpr ⟨rfl, hv_eq⟩
          have hu_len : u.length ≤ k := by
            have := congrArg List.length huv
            simp [hlen] at this
            omega
          have hv_len : v.length = k - u.length := by
            have := congrArg List.length huv
            simp [hlen] at this
            omega
          refine ⟨u.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨u, ?_, ?_⟩⟩
          · rw [mem_incWords]
            refine ⟨rfl, fun x hx => ⟨(hbd x (huv ▸ List.mem_append_left v hx)).1, hu_le x hx⟩, ?_⟩
            exact (List.pairwise_append.mp (huv.symm ▸ hpw)).1
          · rw [← hv_len, ← hv_rep, huv]
        · rintro ⟨i, hi, hw⟩
          rw [Finset.mem_range] at hi
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          rw [mem_incWords] at hu
          refine ⟨by simp [hu.1]; omega, fun x hx => ?_, ?_⟩
          · rcases List.mem_append.mp hx with hxu | hxr
            · have := hu.2.1 x hxu; omega
            · rw [List.mem_replicate] at hxr; omega
          · rw [List.pairwise_append]
            refine ⟨hu.2.2, ?_, fun x hx y hy => ?_⟩
            · exact List.pairwise_replicate.mpr (Or.inr (by simp [natInc]))
            · rw [List.mem_replicate] at hy
              have := (hu.2.1 x hx).2
              simp [natInc]; omega
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_one, Finset.card_image_of_injective]
        intro u1 u2 h
        exact List.append_cancel_right h
      · intro i hi j hj hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hwi hwj
        rcases Finset.mem_image.mp hwi with ⟨u1, hu1, rfl⟩
        rcases Finset.mem_image.mp hwj with ⟨u2, hu2, heq⟩
        rw [mem_incWords] at hu1 hu2
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        have hcnt : ∀ (u : List ℕ) (m : ℕ), (∀ x ∈ u, x ≤ t) →
            (u ++ List.replicate m (t + 1)).count (t + 1) = m := by
          intro u m hle
          rw [List.count_append, List.count_replicate_self]
          have : u.count (t + 1) = 0 := List.count_eq_zero.mpr (fun h => by
            have := hle _ h; omega)
          omega
        have hc1 := hcnt u1 (k - i) (fun x hx => (hu1.2.1 x hx).2)
        have hc2 := hcnt u2 (k - j) (fun x hx => (hu2.2.1 x hx).2)
        have hce : (u1 ++ List.replicate (k - i) (t + 1)).count (t + 1) =
            (u2 ++ List.replicate (k - j) (t + 1)).count (t + 1) := congrArg (List.count (t + 1)) heq.symm
        omega
    have hmul := genPoly_mul_of_conv D (fun i => (incWords true t i).card) (fun _ => 1)
      (fun k => (incWords true (t + 1) k).card) hconv
    rw [pow_succ]
    exact polyEqMod_trans hmul (polyEqMod_mul ih (genPoly_const_one D))

private lemma genPoly_incWords_false (D t : ℕ) :
    polyEqMod D (genPoly D (fun k => (incWords false t k).card))
      ((1 + Polynomial.X) ^ t) := by
  induction t with
  | zero =>
    have h0 : ∀ k ≤ D, (incWords false 0 k).card = if k = 0 then 1 else 0 := by
      intro k _
      cases k with
      | zero =>
        have : incWords false 0 0 = {[]} := by
          ext u; cases u <;> simp [mem_incWords]
        simp [this]
      | succ m =>
        have : incWords false 0 (m + 1) = ∅ := by
          ext u
          simp only [mem_incWords, Finset.notMem_empty, iff_false, not_and]
          intro hlen hbd _
          cases u with
          | nil => simp at hlen
          | cons a _ =>
            have := hbd a (by simp)
            omega
        simp [this]
    have heq : polyEqMod D (genPoly D (fun k => (incWords false 0 k).card))
        (genPoly D (fun k => if k = 0 then 1 else 0)) := by
      intro k hk
      rw [genPoly_coeff D _ k hk, genPoly_coeff D _ k hk, h0 k hk]
    simpa using polyEqMod_trans heq (genPoly_delta_zero D)
  | succ t ih =>
    have hconv : ∀ k ≤ D, (incWords false (t + 1) k).card =
        ∑ i ∈ Finset.range (k + 1),
          (incWords false t i).card * (if k - i ≤ 1 then 1 else 0) := by
      intro k _
      have hbi : (incWords false (t + 1) k).card =
          ((Finset.range (k + 1)).biUnion fun i =>
            if k - i ≤ 1 then
              (incWords false t i).image (fun u => u ++ List.replicate (k - i) (t + 1))
            else ∅).card := by
        congr 1
        ext w
        rw [mem_incWords, Finset.mem_biUnion]
        constructor
        · rintro ⟨hlen, hbd, hpw⟩
          let u := w.takeWhile (fun y => decide (y ≤ t))
          let v := w.dropWhile (fun y => decide (y ≤ t))
          have huv : u ++ v = w := List.takeWhile_append_dropWhile
          have hu_le : ∀ x ∈ u, x ≤ t := fun x hx =>
            of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ≤ t)) hx)
          have hv_eq : ∀ x ∈ v, x = t + 1 := by
            intro x hx
            have hx_w : x ∈ w := huv ▸ List.mem_append_right u hx
            have hle_x := (hbd x hx_w).2
            cases hv : v with
            | nil => rw [hv] at hx; simp at hx
            | cons b v' =>
              have hb_not : ¬ (b ≤ t) := by
                have := head_dropWhile_false (fun y => decide (y ≤ t)) w b v' hv
                simpa using this
              have hpw_v : (b :: v').Pairwise (natInc false) := by
                have hpw_uv : (u ++ v).Pairwise (natInc false) := huv.symm ▸ hpw
                rw [hv] at hpw_uv
                exact (List.pairwise_append.mp hpw_uv).2.1
              rw [hv] at hx
              rcases List.mem_cons.mp hx with rfl | hxv'
              · omega
              · have hbx : b < x := (List.pairwise_cons.mp hpw_v).1 x hxv'
                omega
          have hv_len_le : v.length ≤ 1 := by
            cases hv : v with
            | nil => simp
            | cons b v' =>
              cases hv' : v' with
              | nil => simp
              | cons c v'' =>
                have hpw_v : (b :: c :: v'').Pairwise (natInc false) := by
                  have hpw_uv : (u ++ v).Pairwise (natInc false) := huv.symm ▸ hpw
                  rw [hv, hv'] at hpw_uv
                  exact (List.pairwise_append.mp hpw_uv).2.1
                have hbc : b < c := (pairwise_natInc_cons_cons.mp hpw_v).1
                have hb := hv_eq b (by rw [hv]; simp)
                have hc := hv_eq c (by rw [hv, hv']; simp)
                omega
          have hv_rep : v = List.replicate v.length (t + 1) :=
            List.eq_replicate_iff.mpr ⟨rfl, hv_eq⟩
          have hu_len : u.length ≤ k := by
            have := congrArg List.length huv
            simp [hlen] at this
            omega
          have hv_len : v.length = k - u.length := by
            have := congrArg List.length huv
            simp [hlen] at this
            omega
          refine ⟨u.length, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [show k - u.length ≤ 1 by omega, ↓reduceIte, Finset.mem_image]
          refine ⟨u, ?_, by rw [← hv_len, ← hv_rep, huv]⟩
          rw [mem_incWords]
          refine ⟨rfl, fun x hx => ⟨(hbd x (huv ▸ List.mem_append_left v hx)).1, hu_le x hx⟩, ?_⟩
          exact (List.pairwise_append.mp (huv.symm ▸ hpw)).1
        · rintro ⟨i, hi, hw⟩
          rw [Finset.mem_range] at hi
          split_ifs at hw with hle1
          · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            rw [mem_incWords] at hu
            refine ⟨by simp [hu.1]; omega, fun x hx => ?_, ?_⟩
            · rcases List.mem_append.mp hx with hxu | hxr
              · have := hu.2.1 x hxu; omega
              · rw [List.mem_replicate] at hxr; omega
            · rw [List.pairwise_append]
              refine ⟨hu.2.2, ?_, fun x hx y hy => ?_⟩
              · cases hki : k - i with
                | zero => simp
                | succ m =>
                  have hm : m = 0 := by omega
                  subst hm; simp
              · rw [List.mem_replicate] at hy
                have := (hu.2.1 x hx).2
                simp [natInc]; omega
          · simp at hw
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hle1
        · rw [mul_one, Finset.card_image_of_injective]
          intro u1 u2 h
          exact List.append_cancel_right h
        · simp
      · intro i hi j hj hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hwi hwj
        split_ifs at hwi with h1
        · split_ifs at hwj with h2
          · rcases Finset.mem_image.mp hwi with ⟨u1, hu1, rfl⟩
            rcases Finset.mem_image.mp hwj with ⟨u2, hu2, heq⟩
            rw [mem_incWords] at hu1 hu2
            rw [Finset.mem_coe, Finset.mem_range] at hi hj
            have hcnt : ∀ (u : List ℕ) (m : ℕ), (∀ x ∈ u, x ≤ t) →
                (u ++ List.replicate m (t + 1)).count (t + 1) = m := by
              intro u m hle
              rw [List.count_append, List.count_replicate_self]
              have : u.count (t + 1) = 0 := List.count_eq_zero.mpr (fun h => by
                have := hle _ h; omega)
              omega
            have hc1 := hcnt u1 (k - i) (fun x hx => (hu1.2.1 x hx).2)
            have hc2 := hcnt u2 (k - j) (fun x hx => (hu2.2.1 x hx).2)
            have hce : (u1 ++ List.replicate (k - i) (t + 1)).count (t + 1) =
                (u2 ++ List.replicate (k - j) (t + 1)).count (t + 1) := congrArg (List.count (t + 1)) heq.symm
            omega
          · simp at hwj
        · simp at hwi
    have hmul := genPoly_mul_of_conv D (fun i => (incWords false t i).card)
      (fun m => if m ≤ 1 then 1 else 0)
      (fun k => (incWords false (t + 1) k).card) hconv
    rw [pow_succ]
    exact polyEqMod_trans hmul (polyEqMod_mul ih (genPoly_zero_one D))


-- Flattened words with prescribed zeros and j-reduction

private noncomputable def wordFinset (k t j : ℕ) (wr wl : Bool) : Finset (List ℕ) := by
  classical
  exact (wordsOfLen (k + j) t).filter fun w => w.count 0 = j ∧ listFlattened wr wl w

private noncomputable def wordCount (k t j : ℕ) (wr wl : Bool) : ℕ :=
  (wordFinset k t j wr wl).card

private lemma mem_wordFinset {k t j : ℕ} {wr wl : Bool} {w : List ℕ} :
    w ∈ wordFinset k t j wr wl ↔
      w.length = k + j ∧ (∀ x ∈ w, x ≤ t) ∧ w.count 0 = j ∧ listFlattened wr wl w := by
  classical
  unfold wordFinset
  rw [Finset.mem_filter, mem_wordsOfLen]
  tauto

private lemma natInc_le {weak : Bool} {a b : ℕ} (h : natInc weak a b) : a ≤ b := by
  cases weak <;> simp only [natInc, Bool.false_eq_true, ↓reduceIte] at h <;> omega

private lemma run_head_le_mem {wr : Bool} {a : ℕ} {r : List ℕ}
    (hpw : (a :: r).Pairwise (natInc wr)) {x : ℕ} (hx : x ∈ a :: r) : a ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hxr
  · exact le_rfl
  · exact natInc_le ((List.pairwise_cons.mp hpw).1 x hxr)

private lemma flattened_head_zero_of_mem_zero {wr wl : Bool} {a : ℕ} {rest : List ℕ}
    (hflat : listFlattened wr wl (a :: rest)) (h0 : 0 ∈ a :: rest) : a = 0 := by
  have hv := (listFlattened_iff_validRunList wr wl (a :: rest)).mp hflat
  rcases splitRuns_cons_shape wr a rest with ⟨r0, rs, hrs⟩
  rw [hrs] at hv
  have hmem_flat : 0 ∈ ((a :: r0) :: rs).flatten := by
    rw [← hrs, splitRuns_flatten]; exact h0
  rw [List.mem_flatten] at hmem_flat
  rcases hmem_flat with ⟨r, hrR, h0r⟩
  rcases List.mem_cons.mp hrR with rfl | hrrs
  · have := run_head_le_mem (hv.1 (a :: r0) (by simp)).2 h0r
    omega
  · rcases hv.1 r (by simp [hrrs]) with ⟨hrne, hrpw⟩
    cases r with
    | nil => exact absurd rfl hrne
    | cons b rb =>
      have hb0 : b = 0 := by
        have := run_head_le_mem hrpw h0r
        omega
      have hpw_hd : (a :: runHeads rs).Pairwise (natInc wl) := by
        simpa [runHeads] using hv.2.2
      have hb_mem : b ∈ runHeads rs := by
        unfold runHeads
        exact List.mem_map.mpr ⟨b :: rb, hrrs, rfl⟩
      have hab : a ≤ b := natInc_le ((List.pairwise_cons.mp hpw_hd).1 b hb_mem)
      omega

private lemma wordFinset_starts_zero {k t j : ℕ} {wr wl : Bool} (hj : 1 ≤ j)
    {w : List ℕ} (hw : w ∈ wordFinset k t j wr wl) : ∃ rest, w = 0 :: rest := by
  rw [mem_wordFinset] at hw
  cases w with
  | nil => simp at hw; omega
  | cons a rest =>
    have h0 : 0 ∈ a :: rest := List.count_pos_iff.mp (by omega)
    have ha : a = 0 := flattened_head_zero_of_mem_zero hw.2.2.2 h0
    exact ⟨rest, by rw [ha]⟩

private lemma splitRuns_append_zero_weak {u w' : List ℕ} {wr : Bool}
    (hu_pos : ∀ x ∈ u, 1 ≤ x) (hu_pw : u.Pairwise (natInc wr))
    (hw'_zero : ∃ rest, w' = 0 :: rest) :
    splitRuns wr (0 :: u ++ w') =
      if wr = true ∧ u = [] then
        match splitRuns wr w' with
        | [] => [[0]]
        | r :: rs => (0 :: r) :: rs
      else
        (0 :: u) :: splitRuns wr w' := by
  rcases hw'_zero with ⟨rest, rfl⟩
  rcases splitRuns_cons_shape wr 0 rest with ⟨r1, rs1, hrs1⟩
  have hmem_w' := splitRuns_mem wr (0 :: rest)
  have hbrk_w' := splitRuns_breaks wr (0 :: rest)
  rw [hrs1] at hmem_w' hbrk_w' ⊢
  by_cases hcond : wr = true ∧ u = []
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, List.singleton_append]
    unfold splitRuns
    rw [hrs1]
    simp [natInc]
  · simp only [hcond, ↓reduceIte]
    have hmem_all : ∀ r ∈ (0 :: u) :: (0 :: r1) :: rs1, r ≠ [] ∧ r.Pairwise (natInc wr) := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hu_pw⟩
        have := hu_pos x hx
        cases wr
        · simp [natInc]; omega
        · simp [natInc]
      · exact hmem_w' r hr'
    have hbrk_all : runsBreak wr ((0 :: u) :: (0 :: r1) :: rs1) := by
      refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, hbrk_w'⟩
      cases u with
      | nil =>
        have hwrf : wr = false := by
          cases wr
          · rfl
          · exact absurd ⟨rfl, rfl⟩ hcond
        simp [hwrf, natInc]
      | cons b u' =>
        have hlast_mem : (0 :: b :: u').getLast (List.cons_ne_nil _ _) ∈ b :: u' := by
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact List.getLast_mem (List.cons_ne_nil _ _)
        have hpos : 1 ≤ (0 :: b :: u').getLast (List.cons_ne_nil _ _) := hu_pos _ hlast_mem
        cases wr <;> simp only [natInc, Bool.false_eq_true, ↓reduceIte, List.head_cons] <;> omega
    have h := splitRuns_of_valid wr ((0 :: u) :: (0 :: r1) :: rs1) hmem_all hbrk_all
    have hflat : ((0 :: u) :: (0 :: r1) :: rs1).flatten = 0 :: u ++ (0 :: rest) := by
      simp only [List.flatten_cons]
      have hf1 : ((0 :: r1) :: rs1).flatten = 0 :: rest := by
        rw [← hrs1, splitRuns_flatten]
      rw [← List.flatten_cons, hf1]
    rw [hflat] at h
    exact h

private lemma flattened_cons_zero_append_weakLeaders {wr : Bool} {u w' : List ℕ}
    (hu_pos : ∀ x ∈ u, 1 ≤ x) (hu_pw : u.Pairwise (natInc wr))
    (hw'_zero : ∃ rest, w' = 0 :: rest) :
    listFlattened wr true (0 :: u ++ w') ↔ listFlattened wr true w' := by
  rw [listFlattened_iff_runHeads_pairwise, listFlattened_iff_runHeads_pairwise]
  rw [splitRuns_append_zero_weak hu_pos hu_pw hw'_zero]
  rcases hw'_zero with ⟨rest, rfl⟩
  rcases splitRuns_cons_shape wr 0 rest with ⟨r1, rs1, hrs1⟩
  rw [hrs1]
  by_cases hcond : wr = true ∧ u = []
  · simp [hcond, runHeads]
  · simp only [hcond, ↓reduceIte, runHeads, List.map_cons, List.pairwise_cons]
    constructor
    · intro h; exact h.2
    · intro h
      refine ⟨?_, h⟩
      intro x _
      simp [natInc]

private lemma wordCount_weakLeaders_succ (wr : Bool) (t j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    wordCount k t (j + 1) wr true =
      ∑ i ∈ Finset.range (k + 1), (incWords wr t i).card * wordCount (k - i) t j wr true := by
  unfold wordCount
  have hbi : (wordFinset k t (j + 1) wr true).card =
      ((Finset.range (k + 1)).biUnion fun i =>
        ((incWords wr t i) ×ˢ (wordFinset (k - i) t j wr true)).image
          (fun p => 0 :: p.1 ++ p.2)).card := by
    congr 1
    ext w
    rw [mem_wordFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlen, hle, hcnt, hflat⟩
      have h0 : 0 ∈ w := List.count_pos_iff.mp (by omega)
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        have ha : a = 0 := flattened_head_zero_of_mem_zero hflat h0
        subst ha
        let u := rest.takeWhile (fun y => decide (y ≠ 0))
        let w' := rest.dropWhile (fun y => decide (y ≠ 0))
        have huw : u ++ w' = rest := List.takeWhile_append_dropWhile
        have hu_pos : ∀ x ∈ u, 1 ≤ x := by
          intro x hx
          have := of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ≠ 0)) hx)
          omega
        have hu_cnt0 : u.count 0 = 0 :=
          List.count_eq_zero.mpr fun h => by have := hu_pos 0 h; omega
        have hw'_cnt0 : w'.count 0 = j := by
          have hc : (0 :: (u ++ w')).count 0 = j + 1 := by simpa [huw] using hcnt
          rw [List.count_cons_self, List.count_append, hu_cnt0] at hc
          omega
        have hw'_starts0 : ∃ r', w' = 0 :: r' := by
          cases hw' : w' with
          | nil => rw [hw'] at hw'_cnt0; simp at hw'_cnt0; omega
          | cons b r' =>
            have hb := head_dropWhile_false (fun y => decide (y ≠ 0)) rest b r' hw'
            simp at hb
            exact ⟨r', by rw [hb]⟩
        -- u must be Pairwise (natInc wr), else a run leader in u (which is ≥ 1) precedes the 0 starting w'!
        have hu_pw : u.Pairwise (natInc wr) := by
          have hidx_pw : ∀ p q (hp : p < u.length) (hq : q < u.length), p + 1 = q → natInc wr u[p] u[q] := by
            intro p q hp hq hpq
            by_contra hnot
            have hp1 : p + 1 < (0 :: rest).length := by
              have := congrArg List.length huw; simp at this ⊢; omega
            have hq1 : q + 1 < (0 :: rest).length := by
              have := congrArg List.length huw; simp at this ⊢; omega
            have hldr_q : listIsRunLeader wr (0 :: rest) (q + 1) hq1 := by
              intro m hm hmq
              have hm' : m = p + 1 := by omega
              subst hm'
              have hget_p : (0 :: rest)[p + 1] = u[p] := by
                simp only [List.getElem_cons_succ, ← huw, List.getElem_append_left hp]
              have hget_q : (0 :: rest)[q + 1] = u[q] := by
                simp only [List.getElem_cons_succ, ← huw, List.getElem_append_left hq]
              rw [hget_p, hget_q]
              exact hnot
            have hu1 : u.length + 1 < (0 :: rest).length := by
              rcases hw'_starts0 with ⟨r', hr'⟩
              have := congrArg List.length huw; rw [hr'] at this; simp at this ⊢; omega
            have hldr_w' : listIsRunLeader wr (0 :: rest) (u.length + 1) hu1 := by
              intro m hm hmu
              have hm' : m = u.length := by omega
              subst hm'
              have hupos : 0 < u.length := by omega
              have hget_prev : (0 :: rest)[u.length] = u[u.length - 1] := by
                have hsub : u.length = (u.length - 1) + 1 := by omega
                have hlt : u.length - 1 < u.length := by omega
                have h1 : (0 :: rest)[u.length] = (0 :: rest)[(u.length - 1) + 1]'(by omega) := by
                  congr 1
                rw [h1]
                simp only [List.getElem_cons_succ, ← huw, List.getElem_append_left hlt]
              have hget_cur : (0 :: rest)[u.length + 1] = 0 := by
                rcases hw'_starts0 with ⟨r', hr'⟩
                simp only [List.getElem_cons_succ, ← huw, List.getElem_append_right (le_refl u.length),
                  Nat.sub_self, hr', List.getElem_cons_zero]
              rw [hget_prev, hget_cur]
              have hpos_last : 1 ≤ u[u.length - 1] := hu_pos _ (List.getElem_mem _)
              cases wr
              · simp [natInc]
              · simp [natInc]; omega
            have hinc := hflat (q + 1) (u.length + 1) hq1 hu1 (by omega) hldr_q hldr_w'
            have hget_q : (0 :: rest)[q + 1] = u[q] := by
              simp only [List.getElem_cons_succ, ← huw, List.getElem_append_left hq]
            have hget_cur : (0 :: rest)[u.length + 1] = 0 := by
              rcases hw'_starts0 with ⟨r', hr'⟩
              simp only [List.getElem_cons_succ, ← huw, List.getElem_append_right (le_refl u.length),
                Nat.sub_self, hr', List.getElem_cons_zero]
            rw [hget_q, hget_cur] at hinc
            have hpos_q : 1 ≤ u[q] := hu_pos _ (List.getElem_mem _)
            have := natInc_le hinc
            omega
          -- Adjacent natInc implies Pairwise (natInc wr)
          have hchain_pw : ∀ (L : List ℕ),
              (∀ p q (hp : p < L.length) (hq : q < L.length), p + 1 = q → natInc wr L[p] L[q]) →
              L.Pairwise (natInc wr) := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons x xs ihL =>
              intro hL
              cases xs with
              | nil => simp
              | cons y ys =>
                apply pairwise_natInc_cons_cons.mpr
                refine ⟨hL 0 1 (by simp) (by simp) rfl, ihL ?_⟩
                intro p q hp hq hpq
                have := hL (p + 1) (q + 1) (by simp only [List.length_cons] at hp ⊢; omega) (by simp only [List.length_cons] at hq ⊢; omega) (by omega)
                simpa using this
          exact hchain_pw u hidx_pw
        have hflat_w' : listFlattened wr true w' := by
          have hflat' : listFlattened wr true (0 :: u ++ w') := by
            simpa [List.cons_append, huw] using hflat
          exact (flattened_cons_zero_append_weakLeaders hu_pos hu_pw hw'_starts0).mp hflat'
        have hu_len : u.length ≤ k := by
          have h1 := congrArg List.length huw
          have h2 : j ≤ w'.length := by
            have := List.count_le_length (a := 0) (l := w')
            omega
          simp at hlen h1
          omega
        have hw'_len : w'.length = (k - u.length) + j := by
          have h1 := congrArg List.length huw
          simp at hlen h1
          omega
        refine ⟨u.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨(u, w'), ?_, by
          simp [huw]⟩⟩
        rw [Finset.mem_product, mem_incWords, mem_wordFinset]
        refine ⟨⟨rfl, fun x hx => ⟨hu_pos x hx, hle x (by
          rw [← huw]; exact List.mem_cons_of_mem 0 (List.mem_append_left w' hx))⟩, hu_pw⟩,
          ⟨hw'_len, fun x hx => hle x (by
            rw [← huw]; exact List.mem_cons_of_mem 0 (List.mem_append_right u hx)),
            hw'_cnt0, hflat_w'⟩⟩
    · rintro ⟨i, hi, hw⟩
      rw [Finset.mem_range] at hi
      rcases Finset.mem_image.mp hw with ⟨⟨u, w'⟩, hmem, rfl⟩
      rw [Finset.mem_product, mem_incWords, mem_wordFinset] at hmem
      rcases hmem with ⟨⟨hu_len, hu_bd, hu_pw⟩, ⟨hw'_len, hw'_le, hw'_cnt, hw'_flat⟩⟩
      have hw'_starts0 : ∃ r', w' = 0 :: r' :=
        wordFinset_starts_zero hj (mem_wordFinset.mpr ⟨hw'_len, hw'_le, hw'_cnt, hw'_flat⟩)
      have hu_cnt0 : u.count 0 = 0 :=
        List.count_eq_zero.mpr fun h => by have := (hu_bd 0 h).1; omega
      refine ⟨by simp [hu_len, hw'_len]; omega, fun x hx => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_append.mp hx' with hxu | hxw'
          · exact (hu_bd x hxu).2
          · exact hw'_le x hxw'
      · rw [List.cons_append, List.count_cons_self, List.count_append, hu_cnt0, hw'_cnt]
        omega
      · exact (flattened_cons_zero_append_weakLeaders (fun x hx => (hu_bd x hx).1) hu_pw hw'_starts0).mpr hw'_flat
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_product]
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_product, mem_incWords, mem_wordFinset] at hp1 hp2
    have hcons : p1.1 ++ p1.2 = p2.1 ++ p2.2 := by simpa using heq
    have hlen_eq : p1.1.length = p2.1.length := by rw [hp1.1.1, hp2.1.1]
    rcases List.append_inj hcons hlen_eq with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  · intro i hi j' hj' hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨⟨u1, w1⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨⟨u2, w2⟩, h2, heq⟩
    rw [Finset.mem_product, mem_incWords, mem_wordFinset] at h1 h2
    have hw1_0 : ∃ r1, w1 = 0 :: r1 := wordFinset_starts_zero hj (mem_wordFinset.mpr h1.2)
    have hw2_0 : ∃ r2, w2 = 0 :: r2 := wordFinset_starts_zero hj (mem_wordFinset.mpr h2.2)
    have hrest : u1 ++ w1 = u2 ++ w2 := by simpa using heq.symm
    have htw : ∀ (u w' : List ℕ), (∀ x ∈ u, 1 ≤ x) → (∃ r, w' = 0 :: r) →
        (u ++ w').takeWhile (fun y => decide (y ≠ 0)) = u := by
      rintro u w' hpos ⟨r, rfl⟩
      induction u with
      | nil => simp
      | cons a us ihu =>
        have ha : a ≠ 0 := by have := hpos a (by simp); omega
        rw [List.cons_append, List.takeWhile_cons]; simp only [decide_eq_true ha, ↓reduceIte]
        exact congrArg (a :: ·) (ihu (fun x hx => hpos x (by simp [hx])))
    have ht1 := htw u1 w1 (fun x hx => (h1.1.2.1 x hx).1) hw1_0
    have ht2 := htw u2 w2 (fun x hx => (h2.1.2.1 x hx).1) hw2_0
    have hu_eq : u1 = u2 := by
      rw [← ht1, ← ht2, hrest]
    have hlen_eq := congrArg List.length hu_eq
    have h1l : u1.length = i := h1.1.1
    have h2l : u2.length = j' := h2.1.1
    omega

private lemma wordCount_tf_succ (t j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    wordCount k t (j + 1) true false = wordCount k t j true false := by
  unfold wordCount
  apply Finset.card_bij (fun w _ => w.tail)
  · intro w hw
    rw [mem_wordFinset] at hw ⊢
    rcases wordFinset_starts_zero (by omega : 1 ≤ j + 1) (mem_wordFinset.mpr hw) with ⟨rest, rfl⟩
    have hrest0 : 0 ∈ rest := List.count_pos_iff.mp (by
      have := hw.2.2.1; rw [List.count_cons_self] at this; omega)
    cases rest with
    | nil => simp at hrest0
    | cons b rest' =>
      -- b MUST be 0, else 0 in rest' would force a second run leader 0!
      have hb : b = 0 := by
        have hv := (listFlattened_iff_validRunList true false (0 :: b :: rest')).mp hw.2.2.2
        rcases splitRuns_cons_shape true 0 (b :: rest') with ⟨r0, rs, hrs⟩
        rw [hrs] at hv
        have hmem_flat : 0 ∈ (r0 ++ rs.flatten) := by
          have hfl : ((0 :: r0) :: rs).flatten = 0 :: b :: rest' := by
            rw [← hrs, splitRuns_flatten]
          simp only [List.flatten_cons, List.cons_append] at hfl
          have hbr : r0 ++ rs.flatten = b :: rest' := (List.cons.inj hfl).2
          rw [hbr]; exact hrest0
        rcases List.mem_append.mp hmem_flat with h0r0 | h0rs
        · rcases splitRuns_cons_shape true b rest' with ⟨rb, rsb, hrsb⟩
          have hnat : natInc true 0 b := by simp [natInc]
          have hrs_eq : splitRuns true (0 :: b :: rest') = (0 :: b :: rb) :: rsb := by
            unfold splitRuns; rw [hrsb]; simp [hnat]
          rw [hrs] at hrs_eq
          have hr0_eq : r0 = b :: rb := (List.cons.inj (List.cons.inj hrs_eq).1).2
          rw [hr0_eq] at h0r0
          have hpw : (0 :: b :: rb).Pairwise (natInc true) := by
            have := (hv.1 (0 :: r0) (by simp)).2
            rwa [hr0_eq] at this
          have hpw_b : (b :: rb).Pairwise (natInc true) := (List.pairwise_cons.mp hpw).2
          have := run_head_le_mem hpw_b h0r0
          omega
        · rw [List.mem_flatten] at h0rs
          rcases h0rs with ⟨r, hrrs, h0r⟩
          rcases hv.1 r (by simp [hrrs]) with ⟨hrne, hrpw⟩
          cases r with
          | nil => exact absurd rfl hrne
          | cons c rc =>
            have hc0 : c = 0 := by have := run_head_le_mem hrpw h0r; omega
            have hpw_hd : (0 :: runHeads rs).Pairwise (natInc false) := by
              simpa [runHeads] using hv.2.2
            have hc_mem : c ∈ runHeads rs := List.mem_map.mpr ⟨c :: rc, hrrs, rfl⟩
            have hlt : 0 < c := (List.pairwise_cons.mp hpw_hd).1 c hc_mem
            omega
      subst hb
      dsimp only [List.tail_cons]
      refine ⟨by simp at hw ⊢; omega, fun x hx => hw.2.1 x (List.mem_cons_of_mem 0 hx),
        by have := hw.2.2.1; rw [List.count_cons_self] at this; omega, ?_⟩
      have hf := hw.2.2.2
      rw [listFlattened_iff_runHeads_pairwise] at hf ⊢
      rcases splitRuns_cons_shape true 0 rest' with ⟨r1, rs1, hrs1⟩
      have hrs0 : splitRuns true (0 :: 0 :: rest') = (0 :: 0 :: r1) :: rs1 := by
        unfold splitRuns; rw [hrs1]; simp [natInc]
      rw [hrs0] at hf
      rw [hrs1]
      simpa [runHeads] using hf
  · intro w1 hw1 w2 hw2 heq
    rcases wordFinset_starts_zero (by omega : 1 ≤ j + 1) hw1 with ⟨r1, rfl⟩
    rcases wordFinset_starts_zero (by omega : 1 ≤ j + 1) hw2 with ⟨r2, rfl⟩
    simp at heq
    rw [heq]
  · intro w' hw'
    rcases wordFinset_starts_zero hj hw' with ⟨rest', rfl⟩
    rw [mem_wordFinset] at hw'
    refine ⟨0 :: 0 :: rest', ?_, rfl⟩
    rw [mem_wordFinset]
    refine ⟨by simp [hw'.1]; omega, fun x hx => ?_,
      by rw [List.count_cons_self, hw'.2.2.1], ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hw'.2.1 x hx'
    · have hf := hw'.2.2.2
      rw [listFlattened_iff_runHeads_pairwise] at hf ⊢
      rcases splitRuns_cons_shape true 0 rest' with ⟨r1, rs1, hrs1⟩
      have hrs0 : splitRuns true (0 :: 0 :: rest') = (0 :: 0 :: r1) :: rs1 := by
        unfold splitRuns; rw [hrs1]; simp [natInc]
      rw [hrs1] at hf
      rw [hrs0]
      simpa [runHeads] using hf

private lemma wordCount_ff_gt_one (t j : ℕ) (hj : 2 ≤ j) (k : ℕ) :
    wordCount k t j false false = 0 := by
  unfold wordCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_wordFinset] at hw
  rcases hw with ⟨_, _, hcnt, hflat⟩
  -- Every 0 in w is a run leader (since wr = false means ¬ (a < 0) always)
  have h2 : ∃ (i1 i2 : ℕ) (h1 : i1 < w.length) (h2 : i2 < w.length),
      i1 < i2 ∧ w[i1] = 0 ∧ w[i2] = 0 := by
    have hflt : ((List.finRange w.length).filter (fun i => decide (w[i.val] = 0))).length = j := by
      have hmap : (((List.finRange w.length).filter (fun i => decide (w[i.val] = 0))).map
          (fun i => w[i.val])).length = w.count 0 := by
        rw [List.count_eq_length_filter]
        have hof : w = (List.finRange w.length).map (fun i => w[i.val]) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        conv_rhs => rw [hof]
        rw [List.filter_map]
        simp only [List.length_map, Function.comp_def]
        refine congrArg List.length (List.filter_congr fun x _ => by by_cases h0 : w[x.val] = 0 <;> simp [h0])
      simpa [hcnt] using hmap
    let L := (List.finRange w.length).filter (fun i => decide (w[i.val] = 0))
    have hLlen : 2 ≤ L.length := by dsimp [L]; omega
    have hord : L.Pairwise (· < ·) := (List.pairwise_lt_finRange w.length).filter _
    have h0lt : 0 < L.length := by omega
    have h1lt : 1 < L.length := by omega
    have hlt : L[0] < L[1] := (List.pairwise_iff_getElem.mp hord) 0 1 h0lt h1lt (by omega)
    have hm0 : L[0] ∈ L := List.getElem_mem h0lt
    have hm1 : L[1] ∈ L := List.getElem_mem h1lt
    rw [List.mem_filter] at hm0 hm1
    exact ⟨L[0].val, L[1].val, L[0].isLt, L[1].isLt, hlt,
      of_decide_eq_true hm0.2, of_decide_eq_true hm1.2⟩
  rcases h2 with ⟨i1, i2, h1, h2, hlt, hw1, hw2⟩
  have hldr1 : listIsRunLeader false w i1 h1 := by
    intro m _ _; rw [hw1]; simp [natInc]
  have hldr2 : listIsRunLeader false w i2 h2 := by
    intro m _ _; rw [hw2]; simp [natInc]
  have hinc := hflat i1 i2 h1 h2 hlt hldr1 hldr2
  rw [hw1, hw2] at hinc
  simp [natInc] at hinc


-- Shift helpers for {0, 1, ..., t} <-> {0, 2, ..., t + 1}

private def shiftUp (x : ℕ) : ℕ :=
  if x = 0 then 0 else x + 1

private def shiftDown (x : ℕ) : ℕ :=
  if x = 0 then 0 else x - 1

private lemma shiftDown_shiftUp (x : ℕ) : shiftDown (shiftUp x) = x := by
  unfold shiftUp shiftDown
  cases x <;> simp

private lemma shiftUp_shiftDown {x : ℕ} (hx : x ≠ 1) : shiftUp (shiftDown x) = x := by
  unfold shiftUp shiftDown
  cases x with
  | zero => simp
  | succ m =>
    cases m with
    | zero => exact absurd rfl hx
    | succ m' => simp

private lemma natInc_shiftUp (weak : Bool) (a b : ℕ) :
    natInc weak (shiftUp a) (shiftUp b) ↔ natInc weak a b := by
  unfold shiftUp natInc
  cases weak <;> cases a <;> cases b <;> simp

private lemma shiftUp_injective : Function.Injective shiftUp := by
  intro a b h
  have := congrArg shiftDown h
  rwa [shiftDown_shiftUp, shiftDown_shiftUp] at this

private lemma listFlattened_map_shiftUp (wr wl : Bool) (w : List ℕ) :
    listFlattened wr wl (w.map shiftUp) ↔ listFlattened wr wl w := by
  unfold listFlattened listIsRunLeader
  simp only [List.length_map, List.getElem_map, natInc_shiftUp]

private lemma count_zero_map_shiftUp (w : List ℕ) :
    (w.map shiftUp).count 0 = w.count 0 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases a <;> simp [shiftUp, ih]

private lemma pairwise_map_shiftUp (wr : Bool) (u : List ℕ) :
    (u.map shiftUp).Pairwise (natInc wr) ↔ u.Pairwise (natInc wr) := by
  rw [List.pairwise_map]
  simp [natInc_shiftUp]

private lemma wordCount_t0 (wr wl : Bool) (k : ℕ) :
    wordCount k 0 1 wr wl = if k = 0 then 1 else 0 := by
  unfold wordCount
  cases k with
  | zero =>
    have hset : wordFinset 0 0 1 wr wl = {[0]} := by
      ext w
      rw [mem_wordFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hle, hcnt, _⟩
        cases w with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil =>
            have := hle a (by simp)
            simp; omega
          | cons _ _ => simp at hlen
      · rintro rfl
        refine ⟨rfl, by simp, by simp, ?_⟩
        rw [listFlattened_iff_runHeads_pairwise]
        simp [splitRuns, runHeads]
    simp [hset]
  | succ m =>
    have hset : wordFinset (m + 1) 0 1 wr wl = ∅ := by
      ext w
      simp only [mem_wordFinset, Finset.notMem_empty, iff_false, not_and]
      intro hlen hle hcnt _
      have hall : w = List.replicate w.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by have := hle x hx; omega⟩
      have hc : w.count 0 = w.length := by
        conv_lhs => rw [hall]
        simp
      omega
    simp [hset]

private lemma genPoly_wordCount_t0 (D : ℕ) (wr wl : Bool) :
    polyEqMod D (genPoly D (fun k => wordCount k 0 1 wr wl)) 1 := by
  have heq : polyEqMod D (genPoly D (fun k => wordCount k 0 1 wr wl))
      (genPoly D (fun k => if k = 0 then 1 else 0)) := by
    intro k hk
    rw [genPoly_coeff D _ k hk, genPoly_coeff D _ k hk, wordCount_t0]
  exact polyEqMod_trans heq (genPoly_delta_zero D)

-- Nonempty increasing words generating function: p^t - 1 and q^t - 1

private lemma genPoly_nonempty_incWords_true (D t : ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 0 then 0 else (incWords true t k).card))
      ((fubiniGeometric D Polynomial.X) ^ t - 1) := by
  have h0 : (incWords true t 0).card = 1 := by
    have : incWords true t 0 = {[]} := by
      ext u; cases u <;> simp [mem_incWords]
    simp [this]
  have hadd : ∀ k ≤ D, (incWords true t k).card =
      (if k = 0 then 1 else 0) + (if k = 0 then 0 else (incWords true t k).card) := by
    intro k _
    cases k with
    | zero => simp [h0]
    | succ m => simp
  have hg := genPoly_add D (fun k => if k = 0 then 1 else 0)
    (fun k => if k = 0 then 0 else (incWords true t k).card)
    (fun k => (incWords true t k).card) hadd
  have h1 := polyEqMod_trans (polyEqMod_symm hg) (genPoly_incWords_true D t)
  have h2 := polyEqMod_sub h1 (genPoly_delta_zero D)
  intro k hk
  have hk2 := h2 k hk
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add] at hk2 ⊢
  omega

private lemma genPoly_nonempty_incWords_false (D t : ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 0 then 0 else (incWords false t k).card))
      ((1 + Polynomial.X) ^ t - 1) := by
  have h0 : (incWords false t 0).card = 1 := by
    have : incWords false t 0 = {[]} := by
      ext u; cases u <;> simp [mem_incWords]
    simp [this]
  have hadd : ∀ k ≤ D, (incWords false t k).card =
      (if k = 0 then 1 else 0) + (if k = 0 then 0 else (incWords false t k).card) := by
    intro k _
    cases k with
    | zero => simp [h0]
    | succ m => simp
  have hg := genPoly_add D (fun k => if k = 0 then 1 else 0)
    (fun k => if k = 0 then 0 else (incWords false t k).card)
    (fun k => (incWords false t k).card) hadd
  have h1 := polyEqMod_trans (polyEqMod_symm hg) (genPoly_incWords_false D t)
  have h2 := polyEqMod_sub h1 (genPoly_delta_zero D)
  intro k hk
  have hk2 := h2 k hk
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add] at hk2 ⊢
  omega

-- Step 5A: weakRuns = true, j = 1

private noncomputable def noOne0Finset (k t : ℕ) (wl : Bool) : Finset (List ℕ) := by
  classical
  exact (wordFinset k (t + 1) 1 true wl).filter fun w =>
    match splitRuns true w with
    | r0 :: _ => 1 ∉ r0
    | [] => True

private noncomputable def noOne0Count (k t : ℕ) (wl : Bool) : ℕ :=
  (noOne0Finset k t wl).card

private lemma mem_noOne0Finset {k t : ℕ} {wl : Bool} {w : List ℕ} :
    w ∈ noOne0Finset k t wl ↔
      w ∈ wordFinset k (t + 1) 1 true wl ∧
      match splitRuns true w with | r0 :: _ => 1 ∉ r0 | [] => True := by
  classical
  unfold noOne0Finset
  rw [Finset.mem_filter]

private lemma splitRuns_insert_ones_weak {a : ℕ} {u rest : List ℕ}
    (hu_ge2 : ∀ x ∈ u, 2 ≤ x)
    (hruns : ∃ rs, splitRuns true (0 :: u ++ rest) = (0 :: u) :: rs) :
    splitRuns true (0 :: (List.replicate a 1 ++ u) ++ rest) =
      (0 :: List.replicate a 1 ++ u) :: (splitRuns true (0 :: u ++ rest)).tail := by
  rcases hruns with ⟨rs, hrs⟩
  have hmem := splitRuns_mem true (0 :: u ++ rest)
  have hbrk := splitRuns_breaks true (0 :: u ++ rest)
  rw [hrs] at hmem hbrk ⊢
  simp only [List.tail_cons]
  have hu_pw : u.Pairwise (natInc true) :=
    (List.pairwise_cons.mp (hmem (0 :: u) (by simp)).2).2
  have hmem' : ∀ r ∈ (0 :: List.replicate a 1 ++ u) :: rs, r ≠ [] ∧ r.Pairwise (natInc true) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrrs
    · refine ⟨List.cons_ne_nil _ _, ?_⟩
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun x hx => by simp [natInc], ?_⟩
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr (by simp [natInc])), hu_pw, fun x hx y hy => ?_⟩
      rw [List.mem_replicate] at hx
      have := hu_ge2 y hy
      simp [natInc]; omega
    · exact hmem r (by simp [hrrs])
  have hbrk' : runsBreak true ((0 :: List.replicate a 1 ++ u) :: rs) := by
    cases rs with
    | nil => simp [runsBreak]
    | cons r2 rs' =>
      simp only [runsBreak] at hbrk ⊢
      refine ⟨?_, hbrk.2⟩
      rcases hbrk.1 with ⟨h1, h2, hnb⟩
      -- Since 0 :: u breaks before r2 and r2.head ≥ 0, wait: 0 :: u's last must be > r2.head ≥ 0, so u ≠ []!
      have hu_ne : u ≠ [] := by
        intro hu0
        subst hu0
        simp [natInc] at hnb
      refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
      have hlast1 : (0 :: List.replicate a 1 ++ u).getLast (List.cons_ne_nil _ _) = u.getLast hu_ne := by
        exact List.getLast_append_of_ne_nil _ hu_ne
      have hlast2 : (0 :: u).getLast h1 = u.getLast hu_ne := List.getLast_cons hu_ne
      rw [hlast1, ← hlast2]
      exact hnb
  have h := splitRuns_of_valid true ((0 :: List.replicate a 1 ++ u) :: rs) hmem' hbrk'
  have hflat : ((0 :: List.replicate a 1 ++ u) :: rs).flatten =
      0 :: (List.replicate a 1 ++ u) ++ rest := by
    have hf0 : ((0 :: u) :: rs).flatten = 0 :: u ++ rest := by
      rw [← hrs, splitRuns_flatten]
    simp only [List.flatten_cons, List.cons_append] at hf0 ⊢
    have htail_flat : u ++ rs.flatten = u ++ rest := (List.cons.inj hf0).2
    have hrs_flat : rs.flatten = rest := List.append_cancel_left htail_flat
    rw [hrs_flat, List.append_assoc]
  rw [hflat] at h
  exact h

private lemma wordCount_true_peel_ones (t : ℕ) (wl : Bool) (k : ℕ) :
    wordCount k (t + 1) 1 true wl =
      ∑ i ∈ Finset.range (k + 1), 1 * noOne0Count (k - i) t wl := by
  unfold wordCount noOne0Count
  have hbi : (wordFinset k (t + 1) 1 true wl).card =
      ((Finset.range (k + 1)).biUnion fun i =>
        (noOne0Finset (k - i) t wl).image (fun w' => 0 :: List.replicate i 1 ++ w'.tail)).card := by
    congr 1
    ext w
    rw [mem_wordFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlen, hle, hcnt, hflat⟩
      rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
        (mem_wordFinset.mpr ⟨hlen, hle, hcnt, hflat⟩) with ⟨rest, rfl⟩
      rcases splitRuns_cons_shape true 0 rest with ⟨r0, rs, hrs⟩
      have hmem := splitRuns_mem true (0 :: rest)
      have hbrk := splitRuns_breaks true (0 :: rest)
      have hpw_hd := (listFlattened_iff_runHeads_pairwise true wl (0 :: rest)).mp hflat
      rw [hrs] at hmem hbrk hpw_hd
      have hr0_pos : ∀ x ∈ r0, 1 ≤ x := by
        intro x hx
        have hfl : ((0 :: r0) :: rs).flatten = 0 :: rest := by rw [← hrs, splitRuns_flatten]
        have h0rest : rest.count 0 = 0 := by
          rw [List.count_cons_self] at hcnt; omega
        have hx_rest : x ∈ rest := by
          simp only [List.flatten_cons, List.cons_append] at hfl
          rw [← (List.cons.inj hfl).2]
          exact List.mem_append_left _ hx
        by_contra h0
        have hx0 : x = 0 := by omega
        subst hx0
        exact absurd hx_rest (List.count_eq_zero.mp h0rest)
      let a := (r0.takeWhile (fun y => decide (y = 1))).length
      let u := r0.dropWhile (fun y => decide (y = 1))
      have htw : r0.takeWhile (fun y => decide (y = 1)) = List.replicate a 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
          of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y = 1)) hx)⟩
      have hr0_eq : List.replicate a 1 ++ u = r0 := by
        rw [← htw]; exact List.takeWhile_append_dropWhile
      have hu_ge2 : ∀ x ∈ u, 2 ≤ x := by
        intro x hx
        cases hu : u with
        | nil => rw [hu] at hx; simp at hx
        | cons b u' =>
          have hb_ne1 : b ≠ 1 := by
            have := head_dropWhile_false (fun y => decide (y = 1)) r0 b u' hu
            simpa using this
          have hb_pos : 1 ≤ b := hr0_pos b (hr0_eq ▸ List.mem_append_right _ (by rw [hu]; simp))
          have hpw_r0 : r0.Pairwise (natInc true) := (List.pairwise_cons.mp (hmem (0 :: r0) (by simp)).2).2
          have hpw_u : (b :: u').Pairwise (natInc true) := by
            rw [← hr0_eq, hu] at hpw_r0
            exact (List.pairwise_append.mp hpw_r0).2.1
          rw [hu] at hx
          have hbx := run_head_le_mem hpw_u hx
          omega
      have hrest_eq : (List.replicate a 1 ++ u) ++ rs.flatten = rest := by
        have hfl : ((0 :: r0) :: rs).flatten = 0 :: rest := by rw [← hrs, splitRuns_flatten]
        simp only [List.flatten_cons, List.cons_append] at hfl
        rw [hr0_eq]; exact (List.cons.inj hfl).2
      let w' := 0 :: u ++ rs.flatten
      have ha_le : a ≤ k := by
        have := congrArg List.length hrest_eq
        simp at hlen this
        omega
      -- Prove splitRuns true w' = (0 :: u) :: rs
      have hmem_w' : ∀ r ∈ (0 :: u) :: rs, r ≠ [] ∧ r.Pairwise (natInc true) := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrrs
        · refine ⟨List.cons_ne_nil _ _, ?_⟩
          rw [List.pairwise_cons]
          refine ⟨fun x _ => by simp [natInc], ?_⟩
          have hpw_r0 : r0.Pairwise (natInc true) := (List.pairwise_cons.mp (hmem (0 :: r0) (by simp)).2).2
          rw [← hr0_eq] at hpw_r0
          exact (List.pairwise_append.mp hpw_r0).2.1
        · exact hmem r (by simp [hrrs])
      have hbrk_w' : runsBreak true ((0 :: u) :: rs) := by
        cases rs with
        | nil => simp [runsBreak]
        | cons r2 rs' =>
          simp only [runsBreak] at hbrk ⊢
          refine ⟨?_, hbrk.2⟩
          rcases hbrk.1 with ⟨h1, h2, hnb⟩
          -- r2 starts with ≥ 1 (since only one 0 in w!)
          have hr2_pos : 1 ≤ r2.head h2 := by
            have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
            have hmem_r2 : r2.head h2 ∈ rest := by
              rw [← hrest_eq]
              exact List.mem_append_right _ (List.mem_flatten.mpr ⟨r2, by simp, List.head_mem h2⟩)
            by_contra h0
            have : r2.head h2 = 0 := by omega
            rw [this] at hmem_r2
            exact absurd hmem_r2 (List.count_eq_zero.mp h0rest)
          -- Since (0 :: r0).getLast > r2.head ≥ 1, (0 :: r0).getLast ≥ 2, so u ≠ []!
          have hu_ne : u ≠ [] := by
            intro hu0
            rw [hu0, List.append_nil] at hr0_eq
            have hlast_le1 : (0 :: r0).getLast h1 ≤ 1 := by
              have hmem_last := List.getLast_mem h1
              rcases List.mem_cons.mp hmem_last with h0 | hr0m
              · omega
              · have hr0m' : (0 :: r0).getLast h1 ∈ List.replicate a 1 := hr0_eq.symm ▸ hr0m
                rw [List.mem_replicate] at hr0m'; omega
            simp [natInc] at hnb
            omega
          refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
          have hlast_eq : (0 :: r0).getLast h1 = (0 :: u).getLast (List.cons_ne_nil _ _) := by
            rw [List.getLast_cons hu_ne]
            have hr0_ne : r0 ≠ [] := by rw [← hr0_eq]; exact List.append_ne_nil_of_right_ne_nil _ hu_ne
            rw [List.getLast_cons hr0_ne]
            simp only [← hr0_eq, List.getLast_append_of_ne_nil _ hu_ne]
          rwa [← hlast_eq]
      have hsr_w' : splitRuns true w' = (0 :: u) :: rs := by
        have h := splitRuns_of_valid true ((0 :: u) :: rs) hmem_w' hbrk_w'
        simpa [w', List.flatten_cons] using h
      refine ⟨a, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨w', ?_, ?_⟩⟩
      · rw [mem_noOne0Finset, mem_wordFinset]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · have := congrArg List.length hrest_eq
          simp [w'] at hlen this ⊢; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hle x (List.mem_cons_of_mem 0 (hrest_eq ▸ by
              rw [List.append_assoc]; exact List.mem_append_right _ hx'))
        · have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
          have h0u : (u ++ rs.flatten).count 0 = 0 := by
            rw [← hrest_eq, List.append_assoc, List.count_append] at h0rest
            omega
          simp [w', h0u]
        · rw [listFlattened_iff_runHeads_pairwise, hsr_w']
          simpa [runHeads] using hpw_hd
        · rw [hsr_w']
          intro h1
          rcases List.mem_cons.mp h1 with h01 | h1u
          · omega
          · have := hu_ge2 1 h1u; omega
      · simp only [w', List.tail_cons, List.cons_append]
        rw [← List.append_assoc, hrest_eq]
    · rintro ⟨i, hi, hw⟩
      rw [Finset.mem_range] at hi
      rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
      rw [mem_noOne0Finset, mem_wordFinset] at hw'
      rcases hw' with ⟨⟨hlen', hle', hcnt', hflat'⟩, hno1⟩
      rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
        (mem_wordFinset.mpr ⟨hlen', hle', hcnt', hflat'⟩) with ⟨rest', rfl⟩
      rcases splitRuns_cons_shape true 0 rest' with ⟨u, rs, hrs⟩
      rw [hrs] at hno1
      have hfl' : ((0 :: u) :: rs).flatten = 0 :: rest' := by rw [← hrs, splitRuns_flatten]
      have hrest'_eq : u ++ rs.flatten = rest' := by
        simp only [List.flatten_cons, List.cons_append] at hfl'
        exact (List.cons.inj hfl').2
      have h0rest' : rest'.count 0 = 0 := by rw [List.count_cons_self] at hcnt'; omega
      have hu_ge2 : ∀ x ∈ u, 2 ≤ x := by
        intro x hx
        have hne0 : x ≠ 0 := fun h0 => by
          subst h0
          have : 0 ∈ rest' := hrest'_eq ▸ List.mem_append_left _ hx
          exact absurd this (List.count_eq_zero.mp h0rest')
        have hne1 : x ≠ 1 := fun h1 => hno1 (by rw [← h1]; exact List.mem_cons_of_mem 0 hx)
        omega
      have hsr : splitRuns true (0 :: List.replicate i 1 ++ rest') =
          (0 :: List.replicate i 1 ++ u) :: rs := by
        have h := splitRuns_insert_ones_weak (a := i) (u := u) (rest := rs.flatten) hu_ge2
          ⟨rs, by simpa [List.cons_append, hrest'_eq] using hrs⟩
        simpa [List.cons_append, List.append_assoc, hrest'_eq, hrs] using h
      dsimp only [List.tail_cons]
      refine ⟨by simp at hlen' ⊢; omega, fun x hx => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_append.mp hx' with hxr | hxrest
          · rw [List.mem_replicate] at hxr; omega
          · exact hle' x (List.mem_cons_of_mem 0 hxrest)
      · rw [List.cons_append, List.count_cons_self, List.count_append, h0rest']
        have : (List.replicate i 1).count 0 = 0 := List.count_eq_zero.mpr (by simp)
        omega
      · rw [listFlattened_iff_runHeads_pairwise, hsr]
        have hf := (listFlattened_iff_runHeads_pairwise true wl (0 :: rest')).mp hflat'
        rw [hrs] at hf
        simpa [runHeads] using hf
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    apply Finset.card_image_of_injOn
    intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe, mem_noOne0Finset] at hw1 hw2
    rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw1.1 with ⟨r1, rfl⟩
    rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw2.1 with ⟨r2, rfl⟩
    simp only [List.tail_cons, List.cons_append, List.cons.injEq, true_and] at heq
    have hr := List.append_cancel_left heq
    rw [hr]
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨w2, hw2, heq⟩
    rw [mem_noOne0Finset] at hw1 hw2
    rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw1.1 with ⟨r1, rfl⟩
    rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw2.1 with ⟨r2, rfl⟩
    simp only [List.tail_cons, List.cons_append, List.cons.injEq, true_and] at heq
    -- First element of r1 (if any) is ≠ 1, and first element of r2 (if any) is ≠ 1!
    have hfirst_ne1 : ∀ (r : List ℕ), (0 :: r) ∈ noOne0Finset (k - i) t wl ∨ (0 :: r) ∈ noOne0Finset (k - j) t wl →
        ∀ b r', r = b :: r' → b ≠ 1 := by
      intro r hr b r' hreq
      have hno1 : match splitRuns true (0 :: r) with | r0 :: _ => 1 ∉ r0 | [] => True := by
        rcases hr with h | h <;> exact (mem_noOne0Finset.mp h).2
      rw [hreq] at hno1
      rcases splitRuns_cons_shape true b r' with ⟨rb, rsb, hrsb⟩
      have hrs0 : splitRuns true (0 :: b :: r') = (0 :: b :: rb) :: rsb := by
        unfold splitRuns; rw [hrsb]; simp [natInc]
      rw [hrs0] at hno1
      intro hb1
      exact hno1 (by rw [← hb1]; simp)
    have htw_eq : ∀ (m : ℕ) (r : List ℕ), (∀ b r', r = b :: r' → b ≠ 1) →
        ((List.replicate m 1 ++ r).takeWhile (fun y => decide (y = 1))).length = m := by
      intro m r hne
      induction m with
      | zero =>
        cases r with
        | nil => simp
        | cons b r' =>
          have hb := hne b r' rfl
          simp [hb]
      | succ m ihm =>
        rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
        simp only [decide_true, ↓reduceIte, List.length_cons]
        omega
    have hm1 := htw_eq i r1 (hfirst_ne1 r1 (Or.inl (mem_noOne0Finset.mpr hw1)))
    have hm2 := htw_eq j r2 (hfirst_ne1 r2 (Or.inr (mem_noOne0Finset.mpr hw2)))
    have htw_same := congrArg (fun l => (l.takeWhile (fun y => decide (y = 1))).length) heq.symm
    omega


private lemma noOne0Count_rec (t : ℕ) (wl : Bool) (k : ℕ) :
    noOne0Count k t wl =
      wordCount k t 1 true wl +
      ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1),
          (if a = 0 then 0 else 1) * (if i - a = 0 then 0 else (incWords true t (i - a)).card)) *
          (if wl then noOne0Count (k - i) t true else wordCount (k - i) t 1 true false) := by
  unfold noOne0Count wordCount
  -- Partition noOne0Finset k t wl by whether splitRuns has a second run with head = 1
  let hasOneRun : List ℕ → Prop := fun w =>
    match splitRuns true w with
    | _ :: (1 :: _) :: _ => True
    | _ => False
  classical
  have hpart : (noOne0Finset k t wl).card =
      ((noOne0Finset k t wl).filter (fun w => ¬ hasOneRun w)).card +
      ((noOne0Finset k t wl).filter (fun w => hasOneRun w)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not hasOneRun).symm
  rw [hpart]
  congr 1
  · -- Part 1: no second run with head 1 <=> bijection with wordFinset k t 1 true wl via shiftUp
    symm
    apply Finset.card_bij (fun w _ => w.map shiftUp)
    · intro w hw
      rw [Finset.mem_filter, mem_noOne0Finset, mem_wordFinset]
      rw [mem_wordFinset] at hw
      have hne1 : ∀ x ∈ w.map shiftUp, x ≠ 1 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        unfold shiftUp; cases y <;> simp
      refine ⟨⟨⟨by simp [hw.1], fun x hx => ?_, by rw [count_zero_map_shiftUp, hw.2.2.1],
        (listFlattened_map_shiftUp true wl w).mpr hw.2.2.2⟩, ?_⟩, ?_⟩
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have := hw.2.1 y hy
        unfold shiftUp; cases y <;> simp <;> omega
      · cases hrs : splitRuns true (w.map shiftUp) with
        | nil => trivial
        | cons r0 rs =>
          intro h1
          have hfl : (r0 :: rs).flatten = w.map shiftUp := by rw [← hrs, splitRuns_flatten]
          exact hne1 1 (hfl ▸ List.mem_flatten.mpr ⟨r0, by simp, h1⟩) rfl
      · unfold hasOneRun
        cases hrs : splitRuns true (w.map shiftUp) with
        | nil => simp
        | cons r0 rs =>
          cases rs with
          | nil => simp
          | cons r1 rs' =>
            cases r1 with
            | nil => simp
            | cons b r1' =>
              cases b with
              | zero => simp
              | succ b' =>
                cases b' with
                | zero =>
                  have hfl : (r0 :: (1 :: r1') :: rs').flatten = w.map shiftUp := by
                    rw [← hrs, splitRuns_flatten]
                  exact absurd rfl (hne1 1 (hfl ▸ List.mem_flatten.mpr ⟨1 :: r1', by simp, by simp⟩))
                | succ _ => simp
    · intro w1 _ w2 _ heq
      exact List.map_injective_iff.mpr shiftUp_injective heq
    · intro z hz
      rw [Finset.mem_filter, mem_noOne0Finset, mem_wordFinset] at hz
      rcases hz with ⟨⟨⟨hlen, hle, hcnt, hflat⟩, hno1⟩, hnoOneRun⟩
      -- Show 1 ∉ z!
      have h1notin : 1 ∉ z := by
        intro h1z
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
          (mem_wordFinset.mpr ⟨hlen, hle, hcnt, hflat⟩) with ⟨rest, rfl⟩
        rcases splitRuns_cons_shape true 0 rest with ⟨r0, rs, hrs⟩
        have hfl : ((0 :: r0) :: rs).flatten = 0 :: rest := by rw [← hrs, splitRuns_flatten]
        rw [hrs] at hno1
        have h1_flat : 1 ∈ ((0 :: r0) :: rs).flatten := hfl.symm ▸ h1z
        rw [List.mem_flatten] at h1_flat
        rcases h1_flat with ⟨r, hrR, h1r⟩
        rcases List.mem_cons.mp hrR with rfl | hrrs
        · exact hno1 h1r
        · have hv := (listFlattened_iff_validRunList true wl (0 :: rest)).mp hflat
          rw [hrs] at hv
          rcases hv.1 r (by simp [hrrs]) with ⟨hrne, hrpw⟩
          cases r with
          | nil => exact absurd rfl hrne
          | cons c rc =>
            have hc_le1 : c ≤ 1 := run_head_le_mem hrpw h1r
            have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
            have hc_ne0 : c ≠ 0 := fun hc0 => by
              subst hc0
              have : 0 ∈ rest := by
                simp only [List.flatten_cons, List.cons_append] at hfl
                rw [← (List.cons.inj hfl).2]
                exact List.mem_append_right _ (List.mem_flatten.mpr ⟨0 :: rc, hrrs, by simp⟩)
              exact absurd this (List.count_eq_zero.mp h0rest)
            have hc1 : c = 1 := by omega
            subst hc1
            cases rs with
            | nil => simp at hrrs
            | cons r1 rs' =>
              rcases hv.1 r1 (by simp) with ⟨hr1ne, _⟩
              cases r1 with
              | nil => exact absurd rfl hr1ne
              | cons b r1' =>
                have hb_ne0 : b ≠ 0 := fun hb0 => by
                  subst hb0
                  have : 0 ∈ rest := by
                    simp only [List.flatten_cons, List.cons_append] at hfl
                    rw [← (List.cons.inj hfl).2]
                    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨0 :: r1', List.mem_cons_self, List.mem_cons_self⟩)
                  exact absurd this (List.count_eq_zero.mp h0rest)
                have hb_le1 : b ≤ 1 := by
                  rcases List.mem_cons.mp hrrs with heq_r | hrrs'
                  · rcases List.cons.inj heq_r with ⟨rfl, _⟩; exact le_rfl
                  · have hpw_hd : (b :: runHeads rs').Pairwise (natInc wl) := by
                      have := hv.2.2
                      simp only [runHeads, List.map_cons] at this
                      exact (List.pairwise_cons.mp this).2
                    have h1mem : 1 ∈ runHeads rs' := List.mem_map.mpr ⟨1 :: rc, hrrs', rfl⟩
                    exact natInc_le ((List.pairwise_cons.mp hpw_hd).1 1 h1mem)
                have hb1 : b = 1 := by omega
                subst hb1
                apply hnoOneRun
                unfold hasOneRun
                rw [hrs]
                trivial
      refine ⟨z.map shiftDown, ?_, ?_⟩
      · have hz_eq : (z.map shiftDown).map shiftUp = z := by
          rw [List.map_map]
          trans z.map id
          · exact List.map_congr_left fun x hx => shiftUp_shiftDown (fun hx1 => h1notin (hx1 ▸ hx))
          · exact List.map_id z
        rw [mem_wordFinset]
        refine ⟨by simp [hlen], fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hle y hy
          unfold shiftDown; cases y <;> simp <;> omega
        · rw [← count_zero_map_shiftUp, hz_eq, hcnt]
        · rw [← listFlattened_map_shiftUp, hz_eq]; exact hflat
      · rw [List.map_map]
        trans z.map id
        · exact List.map_congr_left fun x hx => shiftUp_shiftDown (fun hx1 => h1notin (hx1 ▸ hx))
        · exact List.map_id z
  · -- Part 2: second run has head 1
    let targetFinset : ℕ → Finset (List ℕ) := fun m =>
      if wl then noOne0Finset m t true else wordFinset m t 1 true false
    let mapFn : ℕ → List ℕ × List ℕ → List ℕ := fun a p =>
      0 :: p.1.map shiftUp ++ List.replicate a 1 ++
        (if wl then p.2.tail else (p.2.map shiftUp).tail)
    have hbi : ((noOne0Finset k t wl).filter (fun w => hasOneRun w)).card =
        ((Finset.range (k + 1)).biUnion fun i =>
          (Finset.range (i + 1)).biUnion fun a =>
            if a = 0 ∨ i - a = 0 then ∅
            else ((incWords true t (i - a)) ×ˢ targetFinset (k - i)).image (mapFn a)).card := by
      congr 1
      ext w
      rw [Finset.mem_filter, mem_noOne0Finset, mem_wordFinset, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨⟨hlen, hle, hcnt, hflat⟩, hno1⟩, hhas⟩
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
          (mem_wordFinset.mpr ⟨hlen, hle, hcnt, hflat⟩) with ⟨rest, rfl⟩
        rcases splitRuns_cons_shape true 0 rest with ⟨u0, rs, hrs⟩
        rw [hrs] at hno1
        unfold hasOneRun at hhas
        rw [hrs] at hhas
        cases rs with
        | nil => simp at hhas
        | cons r1 rs' =>
          cases r1 with
          | nil => simp at hhas
          | cons b r1' =>
            cases b with
            | zero => simp at hhas
            | succ b' =>
              cases b' with
              | succ _ => simp at hhas
              | zero =>
                -- Now splitRuns true (0 :: rest) = (0 :: u0) :: (1 :: r1') :: rs'!
                have hmem := splitRuns_mem true (0 :: rest)
                have hbrk := splitRuns_breaks true (0 :: rest)
                have hpw_hd := (listFlattened_iff_runHeads_pairwise true wl (0 :: rest)).mp hflat
                have hfl : ((0 :: u0) :: (1 :: r1') :: rs').flatten = 0 :: rest := by
                  rw [← hrs, splitRuns_flatten]
                rw [hrs] at hmem hbrk hpw_hd
                have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
                have hrest_eq : u0 ++ (1 :: r1') ++ rs'.flatten = rest := by
                  simp only [List.flatten_cons, List.cons_append] at hfl
                  simpa [List.append_assoc] using (List.cons.inj hfl).2
                -- u0 is nonempty and all elements of u0 are ≥ 2!
                have hu0_ge2 : ∀ x ∈ u0, 2 ≤ x := by
                  intro x hx
                  have hne0 : x ≠ 0 := fun h0 => by
                    subst h0
                    have : 0 ∈ rest := hrest_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx)
                    exact absurd this (List.count_eq_zero.mp h0rest)
                  have hne1 : x ≠ 1 := fun h1 => hno1 (by rw [← h1]; exact List.mem_cons_of_mem 0 hx)
                  omega
                have hu0_ne : u0 ≠ [] := by
                  intro hu00
                  rcases hbrk.1 with ⟨h1, h2, hnb⟩
                  subst hu00
                  simp [natInc] at hnb
                -- Split (1 :: r1') into replicate a 1 ++ u1 where a ≥ 1 and all x ∈ u1 are ≥ 2
                let a := ((1 :: r1').takeWhile (fun y => decide (y = 1))).length
                let u1 := (1 :: r1').dropWhile (fun y => decide (y = 1))
                have ha_pos : 1 ≤ a := by simp [a]
                have htw1 : (1 :: r1').takeWhile (fun y => decide (y = 1)) = List.replicate a 1 :=
                  List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
                    of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y = 1)) hx)⟩
                have hr1_eq : List.replicate a 1 ++ u1 = 1 :: r1' := by
                  rw [← htw1]; exact List.takeWhile_append_dropWhile
                have hu1_ge2 : ∀ x ∈ u1, 2 ≤ x := by
                  intro x hx
                  cases hu1 : u1 with
                  | nil => rw [hu1] at hx; simp at hx
                  | cons c u1' =>
                    have hc_ne1 : c ≠ 1 := by
                      have := head_dropWhile_false (fun y => decide (y = 1)) (1 :: r1') c u1' hu1
                      simpa using this
                    have hc_ne0 : c ≠ 0 := fun hc0 => by
                      subst hc0
                      have : 0 ∈ rest := hrest_eq ▸ List.mem_append_left _
                        (List.mem_append_right _ (hr1_eq ▸ List.mem_append_right _ (by rw [hu1]; simp)))
                      exact absurd this (List.count_eq_zero.mp h0rest)
                    have hpw1 := (hmem (1 :: r1') (by simp)).2
                    have hpw_u1 : (c :: u1').Pairwise (natInc true) := by
                      rw [← hr1_eq, hu1] at hpw1
                      exact (List.pairwise_append.mp hpw1).2.1
                    rw [hu1] at hx
                    have hcx := run_head_le_mem hpw_u1 hx
                    omega
                let w_next := 0 :: u1 ++ rs'.flatten
                -- Show splitRuns true w_next = (0 :: u1) :: rs'
                have hmem_wn : ∀ r ∈ (0 :: u1) :: rs', r ≠ [] ∧ r.Pairwise (natInc true) := by
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hrrs'
                  · refine ⟨List.cons_ne_nil _ _, ?_⟩
                    rw [List.pairwise_cons]
                    refine ⟨fun x _ => by simp [natInc], ?_⟩
                    have hpw1 := (hmem (1 :: r1') (by simp)).2
                    rw [← hr1_eq] at hpw1
                    exact (List.pairwise_append.mp hpw1).2.1
                  · exact hmem r (by simp [hrrs'])
                have hbrk_wn : runsBreak true ((0 :: u1) :: rs') := by
                  cases rs' with
                  | nil => simp [runsBreak]
                  | cons r2 rs'' =>
                    simp only [runsBreak] at hbrk ⊢
                    refine ⟨?_, hbrk.2.2⟩
                    rcases hbrk.2.1 with ⟨h1, h2, hnb⟩
                    have hr2_pos : 1 ≤ r2.head h2 := by
                      have : r2.head h2 ∈ rest := hrest_eq ▸
                        List.mem_append_right _ (List.mem_flatten.mpr ⟨r2, by simp, List.head_mem h2⟩)
                      by_contra h0
                      have : r2.head h2 = 0 := by omega
                      rw [this] at ‹r2.head h2 ∈ rest›
                      exact absurd ‹0 ∈ rest› (List.count_eq_zero.mp h0rest)
                    have hu1_ne : u1 ≠ [] := by
                      intro hu10
                      rw [hu10, List.append_nil] at hr1_eq
                      have hlast_le1 : (1 :: r1').getLast h1 ≤ 1 := by
                        have hm : (1 :: r1').getLast h1 ∈ List.replicate a 1 :=
                          hr1_eq.symm ▸ List.getLast_mem h1
                        rw [List.mem_replicate] at hm; omega
                      simp [natInc] at hnb
                      omega
                    refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
                    have hl1 : (0 :: u1).getLast (List.cons_ne_nil _ _) = u1.getLast hu1_ne :=
                      List.getLast_cons hu1_ne
                    have hl2 : (1 :: r1').getLast h1 = u1.getLast hu1_ne := by
                      have : (List.replicate a 1 ++ u1).getLast (List.append_ne_nil_of_right_ne_nil _ hu1_ne) =
                          u1.getLast hu1_ne := List.getLast_append_of_ne_nil _ hu1_ne
                      simpa [hr1_eq] using this
                    rw [hl1, ← hl2]
                    exact hnb
                have hsr_wn : splitRuns true w_next = (0 :: u1) :: rs' := by
                  have h := splitRuns_of_valid true ((0 :: u1) :: rs') hmem_wn hbrk_wn
                  simpa [w_next, List.flatten_cons] using h
                have hwn_flat : listFlattened true wl w_next := by
                  rw [listFlattened_iff_runHeads_pairwise, hsr_wn]
                  simp only [runHeads, List.map_cons, List.pairwise_cons] at hpw_hd ⊢
                  refine ⟨fun x hx => ?_, hpw_hd.2.2⟩
                  cases wl
                  · have h1x : 1 < x := hpw_hd.2.1 x hx
                    simp [natInc]; omega
                  · simp [natInc]
                have hlen_sum : u0.length + a + (u1 ++ rs'.flatten).length = k := by
                  have h1 := congrArg List.length hrest_eq
                  have h2 := congrArg List.length hr1_eq
                  simp only [List.length_cons, List.length_append, List.length_replicate] at hlen h1 h2 ⊢
                  omega
                let i := a + u0.length
                have hi_le : i ≤ k := by omega
                have hia_eq : i - a = u0.length := by omega
                have hnot0 : ¬ (a = 0 ∨ i - a = 0) := by
                  have : 0 < u0.length := List.length_pos_of_ne_nil hu0_ne
                  omega
                have hu0_shift : (u0.map shiftDown).map shiftUp = u0 := by
                  rw [List.map_map]
                  trans u0.map id
                  · exact List.map_congr_left fun x hx => shiftUp_shiftDown (by have := hu0_ge2 x hx; omega)
                  · exact List.map_id u0
                have hu0_mem : u0.map shiftDown ∈ incWords true t (i - a) := by
                  rw [mem_incWords]
                  refine ⟨by simp [hia_eq], fun x hx => ?_, ?_⟩
                  · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
                    have hge := hu0_ge2 y hy
                    have hle' := hle y (List.mem_cons_of_mem 0 (hrest_eq ▸
                      List.mem_append_left _ (List.mem_append_left _ hy)))
                    unfold shiftDown; cases y <;> simp <;> omega
                  · rw [← pairwise_map_shiftUp, hu0_shift]
                    exact (List.pairwise_cons.mp (hmem (0 :: u0) (by simp)).2).2
                have hwn_word : w_next ∈ wordFinset (k - i) (t + 1) 1 true wl := by
                  rw [mem_wordFinset]
                  refine ⟨by simp only [w_next, List.length_cons, List.length_append] at hlen_sum ⊢; omega, fun x hx => ?_, ?_, hwn_flat⟩
                  · rcases List.mem_cons.mp hx with rfl | hx'
                    · omega
                    · rcases List.mem_append.mp hx' with hxu1 | hxrs'
                      · exact hle x (List.mem_cons_of_mem 0 (hrest_eq ▸
                          List.mem_append_left _ (List.mem_append_right _ (hr1_eq ▸ List.mem_append_right _ hxu1))))
                      · exact hle x (List.mem_cons_of_mem 0 (hrest_eq ▸ List.mem_append_right _ hxrs'))
                  · have h0u1 : (u1 ++ rs'.flatten).count 0 = 0 := by
                      rw [← hrest_eq, ← hr1_eq, List.append_assoc, List.append_assoc, List.count_append,
                        List.count_append] at h0rest
                      omega
                    simp [w_next, h0u1]
                refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨a,
                  Finset.mem_range.mpr (by omega), ?_⟩⟩
                simp only [hnot0, ↓reduceIte, Finset.mem_image]
                cases wl with
                | true =>
                  refine ⟨(u0.map shiftDown, w_next), ?_, ?_⟩
                  · rw [Finset.mem_product]
                    refine ⟨hu0_mem, ?_⟩
                    simp only [targetFinset, ↓reduceIte, mem_noOne0Finset]
                    refine ⟨hwn_word, ?_⟩
                    rw [hsr_wn]
                    intro h1
                    rcases List.mem_cons.mp h1 with h01 | h1u1
                    · omega
                    · have := hu1_ge2 1 h1u1; omega
                  · simp only [mapFn, ↓reduceIte, hu0_shift, w_next, List.tail_cons, List.cons_append]
                    rw [← hrest_eq, ← hr1_eq]
                    simp [List.append_assoc]
                | false =>
                  -- When wl = false, 1 ∉ w_next because all heads in rs' are > 1!
                  have h1notin_wn : 1 ∉ w_next := by
                    intro h1wn
                    rcases List.mem_cons.mp h1wn with h01 | h1'
                    · omega
                    · rcases List.mem_append.mp h1' with h1u1 | h1rs'
                      · have := hu1_ge2 1 h1u1; omega
                      · rw [List.mem_flatten] at h1rs'
                        rcases h1rs' with ⟨r, hrrs', h1r⟩
                        rcases hmem r (by simp [hrrs']) with ⟨hrne, hrpw⟩
                        cases r with
                        | nil => exact absurd rfl hrne
                        | cons c rc =>
                          have hc_le1 : c ≤ 1 := run_head_le_mem hrpw h1r
                          simp only [runHeads, List.map_cons, List.pairwise_cons] at hpw_hd
                          have hc_mem : c ∈ runHeads rs' := List.mem_map.mpr ⟨c :: rc, hrrs', rfl⟩
                          have h1lt : 1 < c := hpw_hd.2.1 c hc_mem
                          omega
                  have hwn_shift : (w_next.map shiftDown).map shiftUp = w_next := by
                    rw [List.map_map]
                    trans w_next.map id
                    · exact List.map_congr_left fun x hx => shiftUp_shiftDown (fun hx1 => h1notin_wn (hx1 ▸ hx))
                    · exact List.map_id w_next
                  refine ⟨(u0.map shiftDown, w_next.map shiftDown), ?_, ?_⟩
                  · rw [Finset.mem_product]
                    refine ⟨hu0_mem, ?_⟩
                    simp only [targetFinset, Bool.false_eq_true, ↓reduceIte, mem_wordFinset]
                    rw [mem_wordFinset] at hwn_word
                    refine ⟨by simp [hwn_word.1], fun x hx => ?_, ?_, ?_⟩
                    · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
                      have := hwn_word.2.1 y hy
                      unfold shiftDown; cases y <;> simp <;> omega
                    · rw [← count_zero_map_shiftUp, hwn_shift, hwn_word.2.2.1]
                    · rw [← listFlattened_map_shiftUp, hwn_shift]; exact hwn_word.2.2.2
                  · dsimp only [mapFn]
                    simp only [Bool.false_eq_true, ↓reduceIte, hu0_shift, hwn_shift]
                    simp only [w_next, List.tail_cons, List.cons_append]
                    rw [← hrest_eq, ← hr1_eq]
                    simp [List.append_assoc]
      · -- Reverse direction of biUnion membership
        rintro ⟨i, hi, hw⟩
        rw [Finset.mem_range] at hi
        rcases Finset.mem_biUnion.mp hw with ⟨a, ha, hw'⟩
        rw [Finset.mem_range] at ha
        split_ifs at hw' with hzero
        · simp at hw'
        · rcases Finset.mem_image.mp hw' with ⟨⟨u0', w2⟩, hmem_prod, rfl⟩
          rw [Finset.mem_product, mem_incWords] at hmem_prod
          rcases hmem_prod with ⟨⟨hu0_len, hu0_bd, hu0_pw⟩, hw2⟩
          have ha_pos : 1 ≤ a := by omega
          have hu0_ne : u0'.map shiftUp ≠ [] := by
            intro h; have := congrArg List.length h; simp [hu0_len] at this; omega
          -- Extract w_next = (if wl then w2 else w2.map shiftUp)
          let w_next := if wl then w2 else w2.map shiftUp
          have hwn_word : w_next ∈ wordFinset (k - i) (t + 1) 1 true wl := by
            cases wl
            · simp only [targetFinset, Bool.false_eq_true, ↓reduceIte, mem_wordFinset] at hw2
              simp only [w_next, Bool.false_eq_true, ↓reduceIte, mem_wordFinset]
              refine ⟨by simp [hw2.1], fun x hx => ?_, by rw [count_zero_map_shiftUp, hw2.2.2.1],
                (listFlattened_map_shiftUp true false w2).mpr hw2.2.2.2⟩
              rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
              have := hw2.2.1 y hy; unfold shiftUp; cases y <;> simp <;> omega
            · simp only [targetFinset, ↓reduceIte, mem_noOne0Finset] at hw2
              simpa [w_next] using hw2.1
          have hwn_no1 : match splitRuns true w_next with | r0 :: _ => 1 ∉ r0 | [] => True := by
            cases wl
            · simp only [w_next, Bool.false_eq_true, ↓reduceIte]
              cases hrs : splitRuns true (w2.map shiftUp) with
              | nil => trivial
              | cons r0 rs =>
                intro h1
                have hfl : (r0 :: rs).flatten = w2.map shiftUp := by rw [← hrs, splitRuns_flatten]
                have h1m : 1 ∈ w2.map shiftUp := hfl ▸ List.mem_flatten.mpr ⟨r0, by simp, h1⟩
                rcases List.mem_map.mp h1m with ⟨y, _, hy⟩
                unfold shiftUp at hy; cases y <;> simp at hy
            · simp only [targetFinset, ↓reduceIte, mem_noOne0Finset] at hw2
              simpa [w_next] using hw2.2
          rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hwn_word with ⟨rest_n, hwn_eq⟩
          rcases splitRuns_cons_shape true 0 rest_n with ⟨u1, rs', hrs'⟩
          rw [hwn_eq, hrs'] at hwn_no1
          have hwn_mem := splitRuns_mem true w_next
          have hwn_brk := splitRuns_breaks true w_next
          have hwn_hd := (listFlattened_iff_runHeads_pairwise true wl w_next).mp (mem_wordFinset.mp hwn_word).2.2.2
          rw [hwn_eq, hrs'] at hwn_mem hwn_brk hwn_hd
          have hfl_n : ((0 :: u1) :: rs').flatten = 0 :: rest_n := by rw [← hrs', splitRuns_flatten]
          have hrest_n_eq : u1 ++ rs'.flatten = rest_n := by
            simp only [List.flatten_cons, List.cons_append] at hfl_n
            exact (List.cons.inj hfl_n).2
          have h0rest_n : rest_n.count 0 = 0 := by
            have hc := (mem_wordFinset.mp hwn_word).2.2.1
            rw [hwn_eq, List.count_cons_self] at hc; omega
          have hu1_ge2 : ∀ x ∈ u1, 2 ≤ x := by
            intro x hx
            have hne0 : x ≠ 0 := fun h0 => by
              subst h0
              exact absurd (hrest_n_eq ▸ List.mem_append_left _ hx) (List.count_eq_zero.mp h0rest_n)
            have hne1 : x ≠ 1 := fun h1 => hwn_no1 (by rw [← h1]; exact List.mem_cons_of_mem 0 hx)
            omega
          have hu0_ge2 : ∀ x ∈ u0'.map shiftUp, 2 ≤ x := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := (hu0_bd y hy).1
            unfold shiftUp; cases y <;> simp <;> omega
          -- Build the run list R = (0 :: u0'.map shiftUp) :: (List.replicate a 1 ++ u1) :: rs'
          let r1_new := List.replicate a 1 ++ u1
          have hr1_cons : ∃ r1_tail, r1_new = 1 :: r1_tail := by
            cases a with
            | zero => omega
            | succ a' => exact ⟨List.replicate a' 1 ++ u1, by simp [r1_new, List.replicate_succ]⟩
          have hR_mem : ∀ r ∈ (0 :: u0'.map shiftUp) :: r1_new :: rs', r ≠ [] ∧ r.Pairwise (natInc true) := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr1
            · refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.pairwise_cons]
              exact ⟨fun x _ => by simp [natInc], (pairwise_map_shiftUp true u0').mpr hu0_pw⟩
            · rcases List.mem_cons.mp hr1 with rfl | hrrs'
              · refine ⟨by rcases hr1_cons with ⟨_, h⟩; rw [h]; exact List.cons_ne_nil _ _, ?_⟩
                rw [List.pairwise_append]
                refine ⟨List.pairwise_replicate.mpr (Or.inr (by simp [natInc])),
                  (List.pairwise_cons.mp (hwn_mem (0 :: u1) (by simp)).2).2, fun x hx y hy => ?_⟩
                rw [List.mem_replicate] at hx
                have := hu1_ge2 y hy
                simp [natInc]; omega
              · exact hwn_mem r (by simp [hrrs'])
          have hR_brk : runsBreak true ((0 :: u0'.map shiftUp) :: r1_new :: rs') := by
            refine ⟨⟨List.cons_ne_nil _ _, by rcases hr1_cons with ⟨_, h⟩; rw [h]; exact List.cons_ne_nil _ _, ?_⟩, ?_⟩
            · rcases hr1_cons with ⟨r1_tail, hr1_eq⟩
              have hlast_mem : (0 :: u0'.map shiftUp).getLast (List.cons_ne_nil _ _) ∈ u0'.map shiftUp := by
                rw [List.getLast_cons hu0_ne]; exact List.getLast_mem hu0_ne
              have hge2 := hu0_ge2 _ hlast_mem
              simp only [hr1_eq, List.head_cons, natInc, ↓reduceIte]
              omega
            · cases rs' with
              | nil => simp [runsBreak]
              | cons r2 rs'' =>
                simp only [runsBreak] at hwn_brk ⊢
                refine ⟨?_, hwn_brk.2⟩
                rcases hwn_brk.1 with ⟨h1, h2, hnb⟩
                have hu1_ne : u1 ≠ [] := by
                  intro hu10; subst hu10; simp [natInc] at hnb
                refine ⟨by rcases hr1_cons with ⟨_, h⟩; rw [h]; exact List.cons_ne_nil _ _, h2, ?_⟩
                have hl1 : r1_new.getLast (by rcases hr1_cons with ⟨_, h⟩; rw [h]; exact List.cons_ne_nil _ _) =
                    u1.getLast hu1_ne := List.getLast_append_of_ne_nil _ hu1_ne
                have hl2 : (0 :: u1).getLast h1 = u1.getLast hu1_ne := List.getLast_cons hu1_ne
                rw [hl1, ← hl2]
                exact hnb
          have hR_flat : ((0 :: u0'.map shiftUp) :: r1_new :: rs').flatten = mapFn a (u0', w2) := by
            simp only [List.flatten_cons, r1_new, mapFn]
            have htail : (if wl then w2.tail else (w2.map shiftUp).tail) = rest_n := by
              have : w_next.tail = rest_n := by rw [hwn_eq]; rfl
              cases wl <;> simpa [w_next] using this
            rw [htail, ← hrest_n_eq]
            simp [List.append_assoc]
          have hsr_map : splitRuns true (mapFn a (u0', w2)) =
              (0 :: u0'.map shiftUp) :: r1_new :: rs' := by
            rw [← hR_flat]
            exact splitRuns_of_valid true _ hR_mem hR_brk
          have hR_hd : (runHeads ((0 :: u0'.map shiftUp) :: r1_new :: rs')).Pairwise (natInc wl) := by
            rcases hr1_cons with ⟨r1_tail, hr1_eq⟩
            simp only [runHeads, List.map_cons, hr1_eq, List.pairwise_cons] at hwn_hd ⊢
            refine ⟨fun x hx => ?_, fun x hx => ?_, hwn_hd.2⟩
            · rcases List.mem_cons.mp hx with rfl | hxrs'
              · cases wl <;> simp [natInc]
              · exact hwn_hd.1 x hxrs'
            · cases wl
              · -- wl = false: every head in rs' is in w2.map shiftUp and ≠ 0, so ≥ 2!
                rcases List.mem_map.mp hx with ⟨r, hrrs', rfl⟩
                rcases hwn_mem r (by simp [hrrs']) with ⟨hrne, _⟩
                cases r with
                | nil => exact absurd rfl hrne
                | cons c rc =>
                  have hc_mem : c ∈ w2.map shiftUp := by
                    have : w2.map shiftUp = w_next := by simp [w_next]
                    rw [this, hwn_eq, ← hfl_n]
                    exact List.mem_flatten.mpr ⟨c :: rc, by simp [hrrs'], by simp⟩
                  rcases List.mem_map.mp hc_mem with ⟨y, _, hy⟩
                  have hc_ne0 : c ≠ 0 := fun hc0 => by
                    subst hc0
                    exact absurd (hrest_n_eq ▸ List.mem_append_right _ (List.mem_flatten.mpr ⟨0 :: rc, hrrs', by simp⟩))
                      (List.count_eq_zero.mp h0rest_n)
                  unfold shiftUp at hy
                  cases y with
                  | zero => simp at hy; omega
                  | succ y' => simp at hy; simp [natInc]; omega
              · -- wl = true: every head in rs' is ≥ 1 (no 0 in rest_n)
                rcases List.mem_map.mp hx with ⟨r, hrrs', rfl⟩
                rcases hwn_mem r (by simp [hrrs']) with ⟨hrne, _⟩
                cases r with
                | nil => exact absurd rfl hrne
                | cons c rc =>
                  have hc_ne0 : c ≠ 0 := fun hc0 => by
                    subst hc0
                    exact absurd (hrest_n_eq ▸ List.mem_append_right _ (List.mem_flatten.mpr ⟨0 :: rc, hrrs', by simp⟩))
                      (List.count_eq_zero.mp h0rest_n)
                  simp [natInc]; omega
          have htail_eq : (if wl then w2.tail else (w2.map shiftUp).tail) = rest_n := by
            have : w_next.tail = rest_n := by rw [hwn_eq]; rfl
            cases wl <;> simpa [w_next] using this
          refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · have hlen_n := (mem_wordFinset.mp hwn_word).1
            rw [hwn_eq] at hlen_n
            simp [mapFn, htail_eq, hu0_len] at hlen_n ⊢
            omega
          · intro x hx
            simp only [mapFn, htail_eq] at hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · rcases List.mem_append.mp hx1 with hx0 | hxr
              · rcases List.mem_cons.mp hx0 with rfl | hxu0
                · omega
                · rcases List.mem_map.mp hxu0 with ⟨y, hy, rfl⟩
                  have := (hu0_bd y hy).2
                  unfold shiftUp; cases y <;> simp <;> omega
              · rw [List.mem_replicate] at hxr; omega
            · exact (mem_wordFinset.mp hwn_word).2.1 x (hwn_eq ▸ List.mem_cons_of_mem 0 hx2)
          · simp only [mapFn, htail_eq, List.cons_append, List.count_cons_self, List.count_append, h0rest_n]
            have h0u0 : (u0'.map shiftUp).count 0 = 0 :=
              List.count_eq_zero.mpr fun h => by have := hu0_ge2 0 h; omega
            have h0r : (List.replicate a 1).count 0 = 0 := List.count_eq_zero.mpr (by simp)
            omega
          · rw [listFlattened_iff_runHeads_pairwise, hsr_map]
            exact hR_hd
          · rw [hsr_map]
            intro h1
            rcases List.mem_cons.mp h1 with h01 | h1u0
            · omega
            · have := hu0_ge2 1 h1u0; omega
          · unfold hasOneRun
            rw [hsr_map]
            rcases hr1_cons with ⟨r1_tail, hr1_eq⟩
            rw [hr1_eq]
            trivial
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.card_biUnion]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases hzero : a = 0 ∨ i - a = 0
        · simp only [hzero, ↓reduceIte, Finset.card_empty]
          rcases hzero with rfl | hia
          · simp
          · simp [hia]
        · simp only [hzero, ↓reduceIte]
          rcases not_or.mp hzero with ⟨ha0, hia0⟩
          have h1 : (if a = 0 then 0 else 1) = 1 := by simp [ha0]
          have h2 : (if i - a = 0 then 0 else (incWords true t (i - a)).card) =
              (incWords true t (i - a)).card := by simp [hia0]
          have hcard_tgt : (targetFinset (k - i)).card =
              if wl then (noOne0Finset (k - i) t true).card else (wordFinset (k - i) t 1 true false).card := by
            cases wl <;> simp [targetFinset]
          rw [h1, h2, one_mul, ← hcard_tgt, ← Finset.card_product]
          apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, Finset.mem_product, mem_incWords] at hp1 hp2
          simp only [mapFn, List.cons_append, List.cons.injEq, true_and] at heq
          have hlen1 : (p1.1.map shiftUp).length = (p2.1.map shiftUp).length := by
            simp [hp1.1.1, hp2.1.1]
          rw [List.append_assoc, List.append_assoc] at heq
          rcases List.append_inj heq hlen1 with ⟨hu_eq, hrest_eq⟩
          have hp11 : p1.1 = p2.1 := List.map_injective_iff.mpr shiftUp_injective hu_eq
          have htail_eq := List.append_cancel_left hrest_eq
          have hp12 : p1.2 = p2.2 := by
            cases wl
            · simp only [targetFinset, Bool.false_eq_true, ↓reduceIte] at hp1 hp2
              simp only [Bool.false_eq_true, ↓reduceIte] at htail_eq
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp1.2 with ⟨r1, hr1⟩
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp2.2 with ⟨r2, hr2⟩
              rw [hr1, hr2] at htail_eq ⊢
              simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons] at htail_eq
              exact congrArg (0 :: ·) (List.map_injective_iff.mpr shiftUp_injective htail_eq)
            · simp only [targetFinset, ↓reduceIte, mem_noOne0Finset] at hp1 hp2
              simp only [↓reduceIte] at htail_eq
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp1.2.1 with ⟨r1, hr1⟩
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp2.2.1 with ⟨r2, hr2⟩
              rw [hr1, hr2] at htail_eq ⊢
              simp only [List.tail_cons] at htail_eq
              rw [htail_eq]
          exact Prod.ext hp11 hp12
      · -- Disjointness across a for fixed i
        intro a1 ha1 a2 ha2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        split_ifs at hw1 with hz1
        · simp at hw1
        · split_ifs at hw2 with hz2
          · simp at hw2
          · rcases Finset.mem_image.mp hw1 with ⟨⟨u1, w1⟩, hp1, rfl⟩
            rcases Finset.mem_image.mp hw2 with ⟨⟨u2, w2⟩, hp2, heq⟩
            rw [Finset.mem_product, mem_incWords] at hp1 hp2
            simp only [mapFn, List.cons_append, List.cons.injEq, true_and] at heq
            have hge2 : ∀ (u : List ℕ), (∀ x ∈ u, 1 ≤ x ∧ x ≤ t) → ∀ x ∈ u.map shiftUp, x ≠ 1 := by
              intro u hu x hx
              rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
              have := (hu y hy).1; unfold shiftUp; cases y <;> simp <;> omega
            have htw_u : ∀ (L : List ℕ) (a : ℕ) (rest : List ℕ),
                (∀ x ∈ L, x ≠ 1) → 1 ≤ a →
                ((L ++ List.replicate a 1) ++ rest).takeWhile (fun y => decide (y ≠ 1)) = L := by
              intro L a rest hne1 ha'
              rw [List.append_assoc]
              induction L with
              | nil =>
                cases a with
                | zero => omega
                | succ a' => simp [List.replicate_succ]
              | cons c cs ihc =>
                have hc := hne1 c (by simp)
                rw [List.cons_append, List.takeWhile_cons]
                simp only [decide_eq_true hc, ↓reduceIte]
                exact congrArg (c :: ·) (ihc (fun x hx => hne1 x (by simp [hx])))
            have ht1 := htw_u (u1.map shiftUp) a1 (if wl then w1.tail else (w1.map shiftUp).tail) (hge2 u1 hp1.1.2.1) (by omega)
            have ht2 := htw_u (u2.map shiftUp) a2 (if wl then w2.tail else (w2.map shiftUp).tail) (hge2 u2 hp2.1.2.1) (by omega)
            have hu_eq : u1.map shiftUp = u2.map shiftUp := by
              rw [← ht1, ← ht2, heq.symm]
            have hlen_eq := congrArg List.length hu_eq
            simp [hp1.1.1, hp2.1.1] at hlen_eq
            rw [Finset.mem_coe, Finset.mem_range] at ha1 ha2
            omega
    · -- Disjointness across i
      intro i1 hi1 i2 hi2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_biUnion.mp hw1 with ⟨a1, ha1, h1⟩
      rcases Finset.mem_biUnion.mp hw2 with ⟨a2, ha2, h2⟩
      split_ifs at h1 with hz1
      · simp at h1
      · split_ifs at h2 with hz2
        · simp at h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨u1, w1⟩, hp1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨u2, w2⟩, hp2, heq⟩
          rw [Finset.mem_product, mem_incWords] at hp1 hp2
          simp only [mapFn, List.cons_append, List.cons.injEq, true_and] at heq
          have hge2 : ∀ (u : List ℕ), (∀ x ∈ u, 1 ≤ x ∧ x ≤ t) → ∀ x ∈ u.map shiftUp, x ≠ 1 := by
            intro u hu x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := (hu y hy).1; unfold shiftUp; cases y <;> simp <;> omega
          have htw_u : ∀ (L : List ℕ) (a : ℕ) (rest : List ℕ),
              (∀ x ∈ L, x ≠ 1) → 1 ≤ a →
              ((L ++ List.replicate a 1) ++ rest).takeWhile (fun y => decide (y ≠ 1)) = L := by
            intro L a rest hne1 ha'
            rw [List.append_assoc]
            induction L with
            | nil =>
              cases a with
              | zero => omega
              | succ a' => simp [List.replicate_succ]
            | cons c cs ihc =>
              have hc := hne1 c (by simp)
              rw [List.cons_append, List.takeWhile_cons]
              simp only [decide_eq_true hc, ↓reduceIte]
              exact congrArg (c :: ·) (ihc (fun x hx => hne1 x (by simp [hx])))
          have ht1 := htw_u (u1.map shiftUp) a1 (if wl then w1.tail else (w1.map shiftUp).tail) (hge2 u1 hp1.1.2.1) (by omega)
          have ht2 := htw_u (u2.map shiftUp) a2 (if wl then w2.tail else (w2.map shiftUp).tail) (hge2 u2 hp2.1.2.1) (by omega)
          have hu_eq : u1.map shiftUp = u2.map shiftUp := by
            rw [← ht1, ← ht2, heq.symm]
          have hlen_u : i1 - a1 = i2 - a2 := by
            have := congrArg List.length hu_eq
            simp [hp1.1.1, hp2.1.1] at this; exact this
          have hrem : List.replicate a1 1 ++ (if wl then w1.tail else (w1.map shiftUp).tail) =
              List.replicate a2 1 ++ (if wl then w2.tail else (w2.map shiftUp).tail) := by
            rw [List.append_assoc, List.append_assoc] at heq
            have h1' : u2.map shiftUp ++ (List.replicate a2 1 ++ (if wl then w2.tail else (w2.map shiftUp).tail)) =
                u2.map shiftUp ++ (List.replicate a1 1 ++ (if wl then w1.tail else (w1.map shiftUp).tail)) := by
              simpa [hu_eq] using heq
            exact (List.append_cancel_left h1').symm
          -- First element of (if wl then w1.tail else (w1.map shiftUp).tail) is ≠ 1!
          have htail_ne1 : ∀ (m : ℕ) (w0 : List ℕ), w0 ∈ targetFinset m →
              ∀ b r', (if wl then w0.tail else (w0.map shiftUp).tail) = b :: r' → b ≠ 1 := by
            intro m w0 hw0 b r' hbeq
            cases wl
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbeq
              have hbm : b ∈ w0.map shiftUp := by
                cases hm : w0.map shiftUp with
                | nil => rw [hm] at hbeq; simp at hbeq
                | cons c cs =>
                  rw [hm] at hbeq; simp at hbeq
                  exact List.mem_cons_of_mem c (hbeq ▸ by simp)
              rcases List.mem_map.mp hbm with ⟨y, _, hy⟩
              unfold shiftUp at hy; cases y <;> simp at hy <;> omega
            · simp only [↓reduceIte] at hbeq
              simp only [targetFinset, ↓reduceIte, mem_noOne0Finset] at hw0
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw0.1 with ⟨r0, hr0⟩
              rw [hr0] at hbeq hw0
              simp only [List.tail_cons] at hbeq
              rw [hbeq] at hw0
              rcases splitRuns_cons_shape true b r' with ⟨rb, rsb, hrsb⟩
              have hrs0 : splitRuns true (0 :: b :: r') = (0 :: b :: rb) :: rsb := by
                unfold splitRuns; rw [hrsb]; simp [natInc]
              rw [hrs0] at hw0
              intro hb1
              exact hw0.2 (by rw [← hb1]; simp)
          have htw_ones : ∀ (m : ℕ) (r : List ℕ), (∀ b r', r = b :: r' → b ≠ 1) →
              ((List.replicate m 1 ++ r).takeWhile (fun y => decide (y = 1))).length = m := by
            intro m r hne1
            induction m with
            | zero =>
              cases r with
              | nil => simp
              | cons b r' => have := hne1 b r' rfl; simp [this]
            | succ m ihm =>
              rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
              simp only [decide_true, ↓reduceIte, List.length_cons]
              omega
          have ha1_eq := htw_ones a1 _ (htail_ne1 (k - i1) w1 hp1.2)
          have ha2_eq := htw_ones a2 _ (htail_ne1 (k - i2) w2 hp2.2)
          have htw_same := congrArg (fun l => (l.takeWhile (fun y => decide (y = 1))).length) hrem
          rw [Finset.mem_range] at ha1 ha2
          omega


private lemma genPoly_wordCount_true_j1 (D t : ℕ) (wl : Bool) :
    polyEqMod D (genPoly D (fun k => wordCount k t 1 true wl))
      (fubiniKernel D t 1 true wl) := by
  let x : Polynomial ℤ := Polynomial.X
  let p := fubiniGeometric D x
  induction t with
  | zero =>
    have h0 := genPoly_wordCount_t0 D true wl
    cases wl <;> simpa [fubiniKernel, p, x] using h0
  | succ t ih =>
    have hpeel : polyEqMod D (genPoly D (fun k => wordCount k (t + 1) 1 true wl))
        (p * genPoly D (fun k => noOne0Count k t wl)) := by
      have hm := genPoly_mul_of_conv D (fun _ => 1) (fun m => noOne0Count m t wl)
        (fun k => wordCount k (t + 1) 1 true wl) (fun k _ => wordCount_true_peel_ones t wl k)
      exact polyEqMod_trans hm (polyEqMod_mul (genPoly_const_one D) (polyEqMod_refl D _))
    let stepCoeff : ℕ → ℕ := fun i =>
      ∑ a ∈ Finset.range (i + 1),
        (if a = 0 then 0 else 1) * (if i - a = 0 then 0 else (incWords true t (i - a)).card)
    have hstepPoly : polyEqMod D (genPoly D stepCoeff) (x * p * (p ^ t - 1)) := by
      have hm := genPoly_mul_of_conv D (fun a => if a = 0 then 0 else 1)
        (fun b => if b = 0 then 0 else (incWords true t b).card) stepCoeff (fun _ _ => rfl)
      exact polyEqMod_trans hm (polyEqMod_mul (genPoly_pos_one D) (genPoly_nonempty_incWords_true D t))
    cases wl with
    | true =>
      have hconv := genPoly_mul_of_conv D stepCoeff (fun m => noOne0Count m t true)
        (fun k => ∑ i ∈ Finset.range (k + 1), stepCoeff i * noOne0Count (k - i) t true)
        (fun _ _ => rfl)
      have hadd := genPoly_add D (fun k => wordCount k t 1 true true)
        (fun k => ∑ i ∈ Finset.range (k + 1), stepCoeff i * noOne0Count (k - i) t true)
        (fun k => noOne0Count k t true) (fun k _ => by
          simpa [stepCoeff] using noOne0Count_rec t true k)
      have hrec : polyEqMod D (genPoly D (fun k => noOne0Count k t true))
          (genPoly D (fun k => wordCount k t 1 true true) +
            (x * p * (p ^ t - 1)) * genPoly D (fun k => noOne0Count k t true)) :=
        polyEqMod_trans hadd (polyEqMod_add (polyEqMod_refl D _)
          (polyEqMod_trans hconv (polyEqMod_mul hstepPoly (polyEqMod_refl D _))))
      have h1u : polyEqMod D
          ((1 - x * p * (p ^ t - 1)) * genPoly D (fun k => noOne0Count k t true))
          (genPoly D (fun k => wordCount k t 1 true true)) := by
        intro k hk
        have hk' := hrec k hk
        have hring : (1 - x * p * (p ^ t - 1)) * genPoly D (fun k => noOne0Count k t true) =
            genPoly D (fun k => noOne0Count k t true) -
              (x * p * (p ^ t - 1)) * genPoly D (fun k => noOne0Count k t true) := by ring
        rw [hring, Polynomial.coeff_sub]
        rw [Polynomial.coeff_add] at hk'
        omega
      have hu0 : (x * p * (p ^ t - 1)).coeff 0 = 0 := by
        simp [x, mul_assoc]
      have hno1 : polyEqMod D (genPoly D (fun k => noOne0Count k t true))
          (fubiniGeometric D (x * p * (p ^ t - 1)) * genPoly D (fun k => wordCount k t 1 true true)) :=
        polyEqMod_eq_geom hu0 h1u
      have hcomb : polyEqMod D (genPoly D (fun k => wordCount k (t + 1) 1 true true))
          (p * (fubiniGeometric D (x * p * (p ^ t - 1)) * fubiniKernel D t 1 true true)) :=
        polyEqMod_trans hpeel (polyEqMod_mul (polyEqMod_refl D p)
          (polyEqMod_trans hno1 (polyEqMod_mul (polyEqMod_refl D _) ih)))
      have hk_eq : p * (fubiniGeometric D (x * p * (p ^ t - 1)) * fubiniKernel D t 1 true true) =
          fubiniKernel D (t + 1) 1 true true := by
        simp only [fubiniKernel, ↓reduceIte, one_mul, Finset.prod_range_succ, pow_succ]
        dsimp only [p, x]
        ring
      rwa [hk_eq] at hcomb
    | false =>
      have hconv := genPoly_mul_of_conv D stepCoeff (fun m => wordCount m t 1 true false)
        (fun k => ∑ i ∈ Finset.range (k + 1), stepCoeff i * wordCount (k - i) t 1 true false)
        (fun _ _ => rfl)
      have hadd := genPoly_add D (fun k => wordCount k t 1 true false)
        (fun k => ∑ i ∈ Finset.range (k + 1), stepCoeff i * wordCount (k - i) t 1 true false)
        (fun k => noOne0Count k t false) (fun k _ => by
          simpa [stepCoeff] using noOne0Count_rec t false k)
      have hno1 : polyEqMod D (genPoly D (fun k => noOne0Count k t false))
          ((1 + x * p * (p ^ t - 1)) * genPoly D (fun k => wordCount k t 1 true false)) := by
        have h1 := polyEqMod_trans hadd (polyEqMod_add (polyEqMod_refl D _)
          (polyEqMod_trans hconv (polyEqMod_mul hstepPoly (polyEqMod_refl D _))))
        have hring : genPoly D (fun k => wordCount k t 1 true false) +
            x * p * (p ^ t - 1) * genPoly D (fun k => wordCount k t 1 true false) =
            (1 + x * p * (p ^ t - 1)) * genPoly D (fun k => wordCount k t 1 true false) := by ring
        rwa [hring] at h1
      have hcomb : polyEqMod D (genPoly D (fun k => wordCount k (t + 1) 1 true false))
          (p * ((1 + x * p * (p ^ t - 1)) * fubiniKernel D t 1 true false)) :=
        polyEqMod_trans hpeel (polyEqMod_mul (polyEqMod_refl D p)
          (polyEqMod_trans hno1 (polyEqMod_mul (polyEqMod_refl D _) ih)))
      have hk_eq : p * ((1 + x * p * (p ^ t - 1)) * fubiniKernel D t 1 true false) =
          fubiniKernel D (t + 1) 1 true false := by
        simp only [fubiniKernel, Bool.false_eq_true, ↓reduceIte, Finset.prod_range_succ, pow_succ]
        dsimp only [p, x]
        ring
      rwa [hk_eq] at hcomb


-- Step 5B: weakRuns = false, j = 1

private lemma genPoly_shift_X (D : ℕ) (c : ℕ → ℕ) :
    polyEqMod D (genPoly D (fun k => if k = 0 then 0 else c (k - 1)))
      (Polynomial.X * genPoly D c) := by
  intro k hk
  rw [genPoly_coeff D _ k hk]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.coeff_X_mul]
    rw [genPoly_coeff D c m (by omega)]

private noncomputable def startOneFinset (k t : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLen k (t + 1)).filter fun z =>
    (∀ x ∈ z, 1 ≤ x) ∧ (∃ r, z = 1 :: r) ∧ listFlattened false true z

private noncomputable def startOneCount (k t : ℕ) : ℕ :=
  (startOneFinset k t).card

private lemma mem_startOneFinset {k t : ℕ} {z : List ℕ} :
    z ∈ startOneFinset k t ↔
      z.length = k ∧ (∀ x ∈ z, 1 ≤ x ∧ x ≤ t + 1) ∧ (∃ r, z = 1 :: r) ∧ listFlattened false true z := by
  classical
  unfold startOneFinset
  rw [Finset.mem_filter, mem_wordsOfLen]
  constructor
  · rintro ⟨⟨hl, hle⟩, hge, h1, hfl⟩
    exact ⟨hl, fun x hx => ⟨hge x hx, hle x hx⟩, h1, hfl⟩
  · rintro ⟨hl, hbd, h1, hfl⟩
    exact ⟨⟨hl, fun x hx => (hbd x hx).2⟩, fun x hx => (hbd x hx).1, h1, hfl⟩

private lemma startOneCount_rec (t k : ℕ) :
    startOneCount k t =
      (if k = 0 then 0 else wordCount (k - 1) t 1 false true) +
      ∑ i ∈ Finset.range (k + 1),
        (if i = 0 then 0 else (incWords false t (i - 1)).card) * startOneCount (k - i) t := by
  unfold startOneCount wordCount
  let hasSecondOne : List ℕ → Prop := fun z =>
    match splitRuns false z with
    | _ :: (1 :: _) :: _ => True
    | _ => False
  classical
  have hpart : (startOneFinset k t).card =
      ((startOneFinset k t).filter (fun z => ¬ hasSecondOne z)).card +
      ((startOneFinset k t).filter (fun z => hasSecondOne z)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not hasSecondOne).symm
  rw [hpart]
  congr 1
  · -- Part 1: no second run with head 1 <=> (if k = 0 then 0 else wordCount (k - 1) t 1 false true)
    cases k with
    | zero =>
      simp only [↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_filter, mem_startOneFinset] at hz
      rcases hz.1.2.2.1 with ⟨r, rfl⟩
      simp at hz
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      symm
      apply Finset.card_bij (fun w _ => 1 :: (w.map shiftUp).tail)
      · intro w hw
        rw [mem_wordFinset] at hw
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1) (mem_wordFinset.mpr hw) with ⟨rest, rfl⟩
        simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons]
        have hrest_pos : ∀ x ∈ rest, 1 ≤ x := by
          intro x hx
          have h0rest : rest.count 0 = 0 := by
            have := hw.2.2.1; rw [List.count_cons_self] at this; omega
          by_contra h0
          have hx0 : x = 0 := by omega
          subst hx0
          exact absurd hx (List.count_eq_zero.mp h0rest)
        have hmap_ge2 : ∀ x ∈ rest.map shiftUp, 2 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hrest_pos y hy; unfold shiftUp; cases y <;> simp <;> omega
        -- Compare splitRuns false (1 :: rest.map shiftUp) with splitRuns false (0 :: rest.map shiftUp)
        have hfl_up : listFlattened false true (0 :: rest.map shiftUp) := by
          have := (listFlattened_map_shiftUp false true (0 :: rest)).mpr hw.2.2.2
          simpa [shiftUp] using this
        rcases splitRuns_cons_shape false 0 (rest.map shiftUp) with ⟨u1, rs', hrs'⟩
        have hmem0 := splitRuns_mem false (0 :: rest.map shiftUp)
        have hbrk0 := splitRuns_breaks false (0 :: rest.map shiftUp)
        have hhd0 := (listFlattened_iff_runHeads_pairwise false true (0 :: rest.map shiftUp)).mp hfl_up
        rw [hrs'] at hmem0 hbrk0 hhd0
        have hfl0 : ((0 :: u1) :: rs').flatten = 0 :: rest.map shiftUp := by
          rw [← hrs', splitRuns_flatten]
        have hrest_eq : u1 ++ rs'.flatten = rest.map shiftUp := by
          simp only [List.flatten_cons, List.cons_append] at hfl0
          exact (List.cons.inj hfl0).2
        have hmem1 : ∀ r ∈ (1 :: u1) :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrrs'
          · refine ⟨List.cons_ne_nil _ _, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, (List.pairwise_cons.mp (hmem0 (0 :: u1) (by simp)).2).2⟩
            have := hmap_ge2 x (hrest_eq ▸ List.mem_append_left _ hx)
            simp [natInc]; omega
          · exact hmem0 r (by simp [hrrs'])
        have hbrk1 : runsBreak false ((1 :: u1) :: rs') := by
          cases rs' with
          | nil => simp [runsBreak]
          | cons r2 rs'' =>
            simp only [runsBreak] at hbrk0 ⊢
            refine ⟨?_, hbrk0.2⟩
            rcases hbrk0.1 with ⟨h1, h2, hnb⟩
            have hu1_ne : u1 ≠ [] := by
              intro hu10; subst hu10
              have hr2_ge2 : 2 ≤ r2.head h2 := hmap_ge2 _ (hrest_eq ▸
                List.mem_append_right _ (List.mem_flatten.mpr ⟨r2, List.mem_cons_self, List.head_mem h2⟩))
              simp [natInc] at hnb; omega
            refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
            have hl1 : (1 :: u1).getLast (List.cons_ne_nil _ _) = u1.getLast hu1_ne := List.getLast_cons hu1_ne
            have hl2 : (0 :: u1).getLast h1 = u1.getLast hu1_ne := List.getLast_cons hu1_ne
            rw [hl1, ← hl2]; exact hnb
        have hsr1 : splitRuns false (1 :: rest.map shiftUp) = (1 :: u1) :: rs' := by
          have h := splitRuns_of_valid false ((1 :: u1) :: rs') hmem1 hbrk1
          simpa [List.flatten_cons, hrest_eq] using h
        rw [Finset.mem_filter, mem_startOneFinset]
        refine ⟨⟨by simp at hw ⊢; omega, fun x hx => ?_, ⟨rest.map shiftUp, rfl⟩, ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
            have h1 := hrest_pos y hy
            have h2 := hw.2.1 y (List.mem_cons_of_mem 0 hy)
            unfold shiftUp; cases y <;> simp <;> omega
        · rw [listFlattened_iff_runHeads_pairwise, hsr1]
          simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd0 ⊢
          refine ⟨fun x hx => ?_, hhd0.2⟩
          rcases List.mem_map.mp hx with ⟨r, hrrs', rfl⟩
          rcases hmem0 r (by simp [hrrs']) with ⟨hrne, _⟩
          cases r with
          | nil => exact absurd rfl hrne
          | cons c rc =>
            have hc_ge2 : 2 ≤ c := hmap_ge2 c (hrest_eq ▸
              List.mem_append_right _ (List.mem_flatten.mpr ⟨c :: rc, hrrs', List.mem_cons_self⟩))
            simp [natInc]; omega
        · unfold hasSecondOne
          rw [hsr1]
          cases rs' with
          | nil => simp
          | cons r2 rs'' =>
            cases r2 with
            | nil => simp
            | cons c rc =>
              have hc_ge2 : 2 ≤ c := hmap_ge2 c (hrest_eq ▸
                List.mem_append_right _ (List.mem_flatten.mpr ⟨c :: rc, List.mem_cons_self, List.mem_cons_self⟩))
              cases c with
              | zero => omega
              | succ c' =>
                cases c' with
                | zero => omega
                | succ _ => simp
      · intro w1 hw1 w2 hw2 heq
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw1 with ⟨r1, rfl⟩
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw2 with ⟨r2, rfl⟩
        simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons, List.cons.injEq, true_and] at heq
        exact congrArg (0 :: ·) (List.map_injective_iff.mpr shiftUp_injective heq)
      · intro z hz
        rw [Finset.mem_filter, mem_startOneFinset] at hz
        rcases hz with ⟨⟨hlen, hbd, ⟨rest, rfl⟩, hflat⟩, hno2⟩
        rcases splitRuns_cons_shape false 1 rest with ⟨u1, rs', hrs'⟩
        have hmem := splitRuns_mem false (1 :: rest)
        have hbrk := splitRuns_breaks false (1 :: rest)
        have hhd := (listFlattened_iff_runHeads_pairwise false true (1 :: rest)).mp hflat
        have hfl : ((1 :: u1) :: rs').flatten = 1 :: rest := by rw [← hrs', splitRuns_flatten]
        rw [hrs'] at hmem hbrk hhd
        have hrest_eq : u1 ++ rs'.flatten = rest := by
          simp only [List.flatten_cons, List.cons_append] at hfl
          exact (List.cons.inj hfl).2
        -- Every element of rest is ≥ 2!
        have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := by
          intro x hx
          rw [← hrest_eq] at hx
          rcases List.mem_append.mp hx with hxu1 | hxrs'
          · have h1x : 1 < x := (List.pairwise_cons.mp (hmem (1 :: u1) (by simp)).2).1 x hxu1
            omega
          · rw [List.mem_flatten] at hxrs'
            rcases hxrs' with ⟨r, hrrs', hxr⟩
            rcases hmem r (by simp [hrrs']) with ⟨hrne, hrpw⟩
            cases r with
            | nil => exact absurd rfl hrne
            | cons c rc =>
              have hcx := run_head_le_mem hrpw hxr
              cases rs' with
              | nil => simp at hrrs'
              | cons r2 rs'' =>
                rcases hmem r2 (by simp) with ⟨hr2ne, _⟩
                cases r2 with
                | nil => exact absurd rfl hr2ne
                | cons b r2' =>
                  have hb_ne1 : b ≠ 1 := by
                    intro hb1; subst hb1
                    apply hno2; unfold hasSecondOne; rw [hrs']; trivial
                  have hb_pos : 1 ≤ b := (hbd b (List.mem_cons_of_mem 1 (hrest_eq ▸
                    List.mem_append_right _ (List.mem_flatten.mpr ⟨b :: r2', List.mem_cons_self, List.mem_cons_self⟩)))).1
                  have hbc : b ≤ c := by
                    rcases List.mem_cons.mp hrrs' with heq | hrrs''
                    · rcases List.cons.inj heq with ⟨rfl, _⟩; exact le_rfl
                    · simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd
                      exact natInc_le (hhd.2.1 c (List.mem_map.mpr ⟨c :: rc, hrrs'', rfl⟩))
                  omega
        -- Check listFlattened false true (0 :: rest)
        have hmem0 : ∀ r ∈ (0 :: u1) :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrrs'
          · refine ⟨List.cons_ne_nil _ _, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, (List.pairwise_cons.mp (hmem (1 :: u1) (by simp)).2).2⟩
            have := hrest_ge2 x (hrest_eq ▸ List.mem_append_left _ hx)
            simp [natInc]; omega
          · exact hmem r (by simp [hrrs'])
        have hbrk0 : runsBreak false ((0 :: u1) :: rs') := by
          cases rs' with
          | nil => simp [runsBreak]
          | cons r2 rs'' =>
            simp only [runsBreak] at hbrk ⊢
            refine ⟨?_, hbrk.2⟩
            rcases hbrk.1 with ⟨h1, h2, hnb⟩
            have hr2_ge2 : 2 ≤ r2.head h2 := hrest_ge2 _ (hrest_eq ▸
              List.mem_append_right _ (List.mem_flatten.mpr ⟨r2, List.mem_cons_self, List.head_mem h2⟩))
            have hu1_ne : u1 ≠ [] := by
              intro hu10; subst hu10; simp [natInc] at hnb; omega
            refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
            have hl1 : (0 :: u1).getLast (List.cons_ne_nil _ _) = u1.getLast hu1_ne := List.getLast_cons hu1_ne
            have hl2 : (1 :: u1).getLast h1 = u1.getLast hu1_ne := List.getLast_cons hu1_ne
            rw [hl1, ← hl2]; exact hnb
        have hsr0 : splitRuns false (0 :: rest) = (0 :: u1) :: rs' := by
          have h := splitRuns_of_valid false ((0 :: u1) :: rs') hmem0 hbrk0
          simpa [List.flatten_cons, hrest_eq] using h
        have hflat0 : listFlattened false true (0 :: rest) := by
          rw [listFlattened_iff_runHeads_pairwise, hsr0]
          simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd ⊢
          exact ⟨fun x _ => by simp [natInc], hhd.2⟩
        have hshift_rest : (rest.map shiftDown).map shiftUp = rest := by
          rw [List.map_map]
          trans rest.map id
          · exact List.map_congr_left fun x hx => shiftUp_shiftDown (by have := hrest_ge2 x hx; omega)
          · exact List.map_id rest
        refine ⟨0 :: rest.map shiftDown, ?_, ?_⟩
        · rw [mem_wordFinset]
          refine ⟨by simp at hlen ⊢; omega, fun x hx => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
              have := (hbd y (List.mem_cons_of_mem 1 hy)).2
              unfold shiftDown; cases y <;> simp <;> omega
          · rw [List.count_cons_self]
            have : (rest.map shiftDown).count 0 = 0 := by
              refine List.count_eq_zero.mpr fun h0 => ?_
              rcases List.mem_map.mp h0 with ⟨y, hy, hy0⟩
              have := hrest_ge2 y hy; unfold shiftDown at hy0; cases y <;> simp at hy0 <;> omega
            omega
          · rw [← listFlattened_map_shiftUp]
            simpa [shiftUp, hshift_rest] using hflat0
        · simp [shiftUp, hshift_rest]
  · -- Part 2: second run has head 1
    have hbi : ((startOneFinset k t).filter (fun z => hasSecondOne z)).card =
        ((Finset.range (k + 1)).biUnion fun i =>
          if i = 0 then ∅
          else ((incWords false t (i - 1)) ×ˢ (startOneFinset (k - i) t)).image
            (fun p => 1 :: p.1.map shiftUp ++ p.2)).card := by
      congr 1
      ext z
      rw [Finset.mem_filter, mem_startOneFinset, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hlen, hbd, ⟨rest, rfl⟩, hflat⟩, hhas⟩
        rcases splitRuns_cons_shape false 1 rest with ⟨u1, rs', hrs'⟩
        unfold hasSecondOne at hhas
        rw [hrs'] at hhas
        cases rs' with
        | nil => simp at hhas
        | cons r2 rs'' =>
          cases r2 with
          | nil => simp at hhas
          | cons b r2' =>
            cases b with
            | zero => simp at hhas
            | succ b' =>
              cases b' with
              | succ _ => simp at hhas
              | zero =>
                have hmem := splitRuns_mem false (1 :: rest)
                have hbrk := splitRuns_breaks false (1 :: rest)
                have hhd := (listFlattened_iff_runHeads_pairwise false true (1 :: rest)).mp hflat
                have hfl : ((1 :: u1) :: (1 :: r2') :: rs'').flatten = 1 :: rest := by
                  rw [← hrs', splitRuns_flatten]
                rw [hrs'] at hmem hbrk hhd
                have hrest_eq : u1 ++ ((1 :: r2') :: rs'').flatten = rest := by
                  simp only [List.flatten_cons, List.cons_append] at hfl
                  exact (List.cons.inj hfl).2
                have hu1_ge2 : ∀ x ∈ u1, 2 ≤ x := fun x hx => by
                  have h1x : 1 < x := (List.pairwise_cons.mp (hmem (1 :: u1) (by simp)).2).1 x hx
                  omega
                have hu1_shift : (u1.map shiftDown).map shiftUp = u1 := by
                  rw [List.map_map]
                  trans u1.map id
                  · exact List.map_congr_left fun x hx => shiftUp_shiftDown (by have := hu1_ge2 x hx; omega)
                  · exact List.map_id u1
                let z2 := ((1 :: r2') :: rs'').flatten
                have hsr_z2 : splitRuns false z2 = (1 :: r2') :: rs'' :=
                  splitRuns_of_valid false _ (fun r hr => hmem r (by simp [hr])) hbrk.2
                have hlen_u1 : u1.length + 1 ≤ k := by
                  have := congrArg List.length hrest_eq
                  simp at hlen this; omega
                refine ⟨u1.length + 1, Finset.mem_range.mpr (by omega), ?_⟩
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel, Finset.mem_image]
                refine ⟨(u1.map shiftDown, z2), ?_, ?_⟩
                · rw [Finset.mem_product, mem_incWords, mem_startOneFinset]
                  refine ⟨⟨by simp, fun x hx => ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
                  · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
                    have h1 := hu1_ge2 y hy
                    have h2 := (hbd y (List.mem_cons_of_mem 1 (hrest_eq ▸ List.mem_append_left _ hy))).2
                    unfold shiftDown; cases y <;> simp <;> omega
                  · rw [← pairwise_map_shiftUp, hu1_shift]
                    exact (List.pairwise_cons.mp (hmem (1 :: u1) (by simp)).2).2
                  · have := congrArg List.length hrest_eq
                    simp [z2] at hlen this ⊢; omega
                  · intro x hx
                    exact hbd x (List.mem_cons_of_mem 1 (hrest_eq ▸ List.mem_append_right _ hx))
                  · exact ⟨r2' ++ rs''.flatten, by simp [z2]⟩
                  · rw [listFlattened_iff_runHeads_pairwise, hsr_z2]
                    exact (List.pairwise_cons.mp hhd).2
                · simp only [hu1_shift, z2, List.cons_append, hrest_eq]
      · rintro ⟨i, hi, hz⟩
        rw [Finset.mem_range] at hi
        split_ifs at hz with hi0
        · simp at hz
        · rcases Finset.mem_image.mp hz with ⟨⟨u1', z2⟩, hmem_p, rfl⟩
          rw [Finset.mem_product, mem_incWords, mem_startOneFinset] at hmem_p
          rcases hmem_p with ⟨⟨hu_len, hu_bd, hu_pw⟩, ⟨hz_len, hz_bd, ⟨r2, rfl⟩, hz_flat⟩⟩
          rcases splitRuns_cons_shape false 1 r2 with ⟨r2', rs'', hrs''⟩
          have hmem2 := splitRuns_mem false (1 :: r2)
          have hbrk2 := splitRuns_breaks false (1 :: r2)
          have hhd2 := (listFlattened_iff_runHeads_pairwise false true (1 :: r2)).mp hz_flat
          have hfl2 : ((1 :: r2') :: rs'').flatten = 1 :: r2 := by rw [← hrs'', splitRuns_flatten]
          rw [hrs''] at hmem2 hbrk2 hhd2
          have hu_ge2 : ∀ x ∈ u1'.map shiftUp, 2 ≤ x := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := (hu_bd y hy).1; unfold shiftUp; cases y <;> simp <;> omega
          have hmem_all : ∀ r ∈ (1 :: u1'.map shiftUp) :: (1 :: r2') :: rs'',
              r ≠ [] ∧ r.Pairwise (natInc false) := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr2
            · refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.pairwise_cons]
              refine ⟨fun x hx => by have := hu_ge2 x hx; simp [natInc]; omega,
                (pairwise_map_shiftUp false u1').mpr hu_pw⟩
            · exact hmem2 r hr2
          have hbrk_all : runsBreak false ((1 :: u1'.map shiftUp) :: (1 :: r2') :: rs'') := by
            refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, hbrk2⟩
            have hlast_ge1 : 1 ≤ (1 :: u1'.map shiftUp).getLast (List.cons_ne_nil _ _) := by
              have hm := List.getLast_mem (List.cons_ne_nil 1 (u1'.map shiftUp))
              rcases List.mem_cons.mp hm with h1 | hu
              · omega
              · have := hu_ge2 _ hu; omega
            simp only [List.head_cons, natInc, Bool.false_eq_true, ↓reduceIte]
            omega
          have hsr_all : splitRuns false (1 :: u1'.map shiftUp ++ 1 :: r2) =
              (1 :: u1'.map shiftUp) :: (1 :: r2') :: rs'' := by
            have h := splitRuns_of_valid false _ hmem_all hbrk_all
            simpa [List.flatten_cons, hfl2] using h
          refine ⟨⟨by simp [hu_len] at hz_len ⊢; omega, fun x hx => ?_,
            ⟨u1'.map shiftUp ++ 1 :: r2, rfl⟩, ?_⟩, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · rcases List.mem_append.mp hx' with hxu | hxz
              · rcases List.mem_map.mp hxu with ⟨y, hy, rfl⟩
                have := hu_bd y hy; unfold shiftUp; cases y <;> simp <;> omega
              · exact hz_bd x hxz
          · rw [listFlattened_iff_runHeads_pairwise, hsr_all]
            simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd2 ⊢
            refine ⟨fun x hx => ?_, hhd2⟩
            rcases List.mem_cons.mp hx with rfl | hx''
            · simp [natInc]
            · exact hhd2.1 x hx''
          · unfold hasSecondOne
            rw [hsr_all]
            trivial
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi0
      · simp
      · rw [← Finset.card_product]
        apply Finset.card_image_of_injOn
        intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, Finset.mem_product, mem_incWords] at hp1 hp2
        simp only [List.cons_append, List.cons.injEq, true_and] at heq
        have hlen_eq : (p1.1.map shiftUp).length = (p2.1.map shiftUp).length := by
          simp [hp1.1.1, hp2.1.1]
        rcases List.append_inj heq hlen_eq with ⟨h1, h2⟩
        exact Prod.ext (List.map_injective_iff.mpr shiftUp_injective h1) h2
    · intro i1 hi1 i2 hi2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      split_ifs at hz1 with h01
      · simp at hz1
      · split_ifs at hz2 with h02
        · simp at hz2
        · rcases Finset.mem_image.mp hz1 with ⟨⟨u1, z1⟩, hp1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨⟨u2, z2⟩, hp2, heq⟩
          rw [Finset.mem_product, mem_incWords, mem_startOneFinset] at hp1 hp2
          simp only [List.cons_append, List.cons.injEq, true_and] at heq
          rcases hp1.2.2.2.1 with ⟨r1, hr1⟩
          rcases hp2.2.2.2.1 with ⟨r2, hr2⟩
          dsimp only at hr1 hr2
          rw [hr1, hr2] at heq
          have htw_u : ∀ (L r : List ℕ), (∀ x ∈ L, x ≠ 1) →
              (L ++ 1 :: r).takeWhile (fun y => decide (y ≠ 1)) = L := by
            intro L r hne1
            induction L with
            | nil => simp
            | cons c cs ihc =>
              have hc := hne1 c (by simp)
              rw [List.cons_append, List.takeWhile_cons]
              simp only [decide_eq_true hc, ↓reduceIte]
              exact congrArg (c :: ·) (ihc (fun x hx => hne1 x (by simp [hx])))
          have hne1 : ∀ (u : List ℕ), (∀ x ∈ u, 1 ≤ x ∧ x ≤ t) → ∀ x ∈ u.map shiftUp, x ≠ 1 := by
            intro u hu x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := (hu y hy).1; unfold shiftUp; cases y <;> simp <;> omega
          have ht1 := htw_u (u1.map shiftUp) r1 (hne1 u1 hp1.1.2.1)
          have ht2 := htw_u (u2.map shiftUp) r2 (hne1 u2 hp2.1.2.1)
          have hu_eq : u1.map shiftUp = u2.map shiftUp := by
            rw [← ht1, ← ht2, heq.symm]
          have hlen_eq := congrArg List.length hu_eq
          simp [hp1.1.1, hp2.1.1] at hlen_eq
          omega

private lemma wordCount_false_rec (t : ℕ) (wl : Bool) (k : ℕ) :
    wordCount k (t + 1) 1 false wl =
      (∑ a ∈ Finset.range (k + 1), (if a ≤ 1 then 1 else 0) * wordCount (k - a) t 1 false wl) +
      (∑ i ∈ Finset.range (k + 1),
        (if i = 0 then 0 else (incWords false (t + 1) i).card) *
          (if wl then startOneCount (k - i) t
           else (if k - i = 0 then 0 else wordCount (k - i - 1) t 1 false false))) := by
  unfold wordCount startOneCount
  let hasOneRun : List ℕ → Prop := fun w =>
    match splitRuns false w with
    | _ :: (1 :: _) :: _ => True
    | _ => False
  classical
  have hpart : (wordFinset k (t + 1) 1 false wl).card =
      ((wordFinset k (t + 1) 1 false wl).filter (fun w => ¬ hasOneRun w)).card +
      ((wordFinset k (t + 1) 1 false wl).filter (fun w => hasOneRun w)).card :=
    (Finset.card_filter_add_card_filter_not hasOneRun).symm.trans (add_comm _ _)
  rw [hpart]
  congr 1
  · -- Part 1: no second run with head 1 <=> (a ∈ {0, 1}, w' ∈ wordFinset (k - a) t 1 false wl)
    have hbi : ((wordFinset k (t + 1) 1 false wl).filter (fun w => ¬ hasOneRun w)).card =
        ((Finset.range (k + 1)).biUnion fun a =>
          if a ≤ 1 then
            (wordFinset (k - a) t 1 false wl).image
              (fun w' => 0 :: List.replicate a 1 ++ (w'.map shiftUp).tail)
          else ∅).card := by
      congr 1
      ext w
      rw [Finset.mem_filter, mem_wordFinset, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hlen, hle, hcnt, hflat⟩, hno1⟩
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
          (mem_wordFinset.mpr ⟨hlen, hle, hcnt, hflat⟩) with ⟨rest, rfl⟩
        rcases splitRuns_cons_shape false 0 rest with ⟨r0, rs, hrs⟩
        have hmem := splitRuns_mem false (0 :: rest)
        have hbrk := splitRuns_breaks false (0 :: rest)
        have hhd := (listFlattened_iff_runHeads_pairwise false wl (0 :: rest)).mp hflat
        have hfl : ((0 :: r0) :: rs).flatten = 0 :: rest := by rw [← hrs, splitRuns_flatten]
        rw [hrs] at hmem hbrk hhd
        have hrest_eq : r0 ++ rs.flatten = rest := by
          simp only [List.flatten_cons, List.cons_append] at hfl
          exact (List.cons.inj hfl).2
        have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
        -- Every element of rs.flatten is ≥ 2 (since ¬ hasOneRun)!
        have hrs_ge2 : ∀ x ∈ rs.flatten, 2 ≤ x := by
          intro x hx
          rw [List.mem_flatten] at hx
          rcases hx with ⟨r, hrrs, hxr⟩
          rcases hmem r (by simp [hrrs]) with ⟨hrne, hrpw⟩
          cases r with
          | nil => exact absurd rfl hrne
          | cons c rc =>
            have hcx := run_head_le_mem hrpw hxr
            cases rs with
            | nil => simp at hrrs
            | cons r1 rs' =>
              rcases hmem r1 (by simp) with ⟨hr1ne, _⟩
              cases r1 with
              | nil => exact absurd rfl hr1ne
              | cons b r1' =>
                have hb_ne1 : b ≠ 1 := by
                  intro hb1; subst hb1; apply hno1; unfold hasOneRun; rw [hrs]; trivial
                have hb_ne0 : b ≠ 0 := fun hb0 => by
                  subst hb0
                  exact absurd (hrest_eq ▸ List.mem_append_right _
                    (List.mem_flatten.mpr ⟨0 :: r1', List.mem_cons_self, List.mem_cons_self⟩))
                    (List.count_eq_zero.mp h0rest)
                have hbc : b ≤ c := by
                  rcases List.mem_cons.mp hrrs with heq | hrrs'
                  · rcases List.cons.inj heq with ⟨rfl, _⟩; exact le_rfl
                  · simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd
                    exact natInc_le (hhd.2.1 c (List.mem_map.mpr ⟨c :: rc, hrrs', rfl⟩))
                omega
        -- Split r0 as (if r0 starts with 1 then 1 :: u0 else u0)
        let a := if r0.head? = some 1 then 1 else 0
        let u0 := if r0.head? = some 1 then r0.tail else r0
        have ha_le1 : a ≤ 1 := by dsimp [a]; split_ifs <;> omega
        have hr0_eq : List.replicate a 1 ++ u0 = r0 := by
          cases r0 with
          | nil => simp [a, u0]
          | cons c r0' =>
            dsimp [a, u0]
            by_cases hc : c = 1
            · subst hc; simp
            · simp [hc]
        have hu0_ge2 : ∀ x ∈ u0, 2 ≤ x := by
          have hr0_pw : r0.Pairwise (natInc false) := (List.pairwise_cons.mp (hmem (0 :: r0) (by simp)).2).2
          have hr0_pos : ∀ x ∈ r0, 1 ≤ x := fun x hx => by
            by_contra h0; have hx0 : x = 0 := (by omega); subst hx0
            exact absurd (hrest_eq ▸ List.mem_append_left _ hx) (List.count_eq_zero.mp h0rest)
          cases r0 with
          | nil => simp [u0]
          | cons c r0' =>
            dsimp [u0]
            by_cases hc : c = 1
            · subst hc
              simp only [List.head?_cons, ↓reduceIte, List.tail_cons]
              intro x hx
              have h1x : 1 < x := (List.pairwise_cons.mp hr0_pw).1 x hx
              omega
            · simp only [List.head?_cons, Option.some.injEq, hc, ↓reduceIte]
              intro x hx
              have hcx := run_head_le_mem hr0_pw hx
              have hcpos := hr0_pos c List.mem_cons_self
              omega
        have hmem_wn : ∀ r ∈ (0 :: u0) :: rs, r ≠ [] ∧ r.Pairwise (natInc false) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrrs
          · refine ⟨List.cons_ne_nil _ _, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun x hx => by have := hu0_ge2 x hx; simp [natInc]; omega, ?_⟩
            have hr0_pw : r0.Pairwise (natInc false) := (List.pairwise_cons.mp (hmem (0 :: r0) (by simp)).2).2
            rw [← hr0_eq] at hr0_pw
            exact (List.pairwise_append.mp hr0_pw).2.1
          · exact hmem r (by simp [hrrs])
        have hbrk_wn : runsBreak false ((0 :: u0) :: rs) := by
          cases rs with
          | nil => simp [runsBreak]
          | cons r1 rs' =>
            simp only [runsBreak] at hbrk ⊢
            refine ⟨?_, hbrk.2⟩
            rcases hbrk.1 with ⟨h1, h2, hnb⟩
            have hr1_ge2 : 2 ≤ r1.head h2 := hrs_ge2 _ (List.mem_flatten.mpr ⟨r1, List.mem_cons_self, List.head_mem h2⟩)
            have hu0_ne : u0 ≠ [] := by
              intro hu00; rw [hu00, List.append_nil] at hr0_eq
              have hlast_le1 : (0 :: r0).getLast h1 ≤ 1 := by
                have hm := List.getLast_mem h1
                rcases List.mem_cons.mp hm with h0 | hr0m
                · omega
                · have hr0m' : (0 :: r0).getLast h1 ∈ List.replicate a 1 := hr0_eq.symm ▸ hr0m
                  rw [List.mem_replicate] at hr0m'; omega
              simp [natInc] at hnb; omega
            refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
            have hl1 : (0 :: u0).getLast (List.cons_ne_nil _ _) = u0.getLast hu0_ne := List.getLast_cons hu0_ne
            have hr0_ne : r0 ≠ [] := by rw [← hr0_eq]; exact List.append_ne_nil_of_right_ne_nil _ hu0_ne
            have hl2 : (0 :: r0).getLast h1 = u0.getLast hu0_ne := by
              rw [List.getLast_cons hr0_ne]
              have : (List.replicate a 1 ++ u0).getLast (List.append_ne_nil_of_right_ne_nil _ hu0_ne) =
                  u0.getLast hu0_ne := List.getLast_append_of_ne_nil _ hu0_ne
              simpa [hr0_eq] using this
            rw [hl1, ← hl2]; exact hnb
        let w_up := 0 :: u0 ++ rs.flatten
        have hsr_up : splitRuns false w_up = (0 :: u0) :: rs := by
          have h := splitRuns_of_valid false ((0 :: u0) :: rs) hmem_wn hbrk_wn
          simpa [w_up, List.flatten_cons] using h
        have hup_ge2 : ∀ x ∈ u0 ++ rs.flatten, 2 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hu0_ge2 x h1
          · exact hrs_ge2 x h2
        have hup_shift : ((u0 ++ rs.flatten).map shiftDown).map shiftUp = u0 ++ rs.flatten := by
          rw [List.map_map]
          trans (u0 ++ rs.flatten).map id
          · exact List.map_congr_left fun x hx => shiftUp_shiftDown (by have := hup_ge2 x hx; omega)
          · exact List.map_id _
        have ha_le_k : a ≤ k := by
          have h1 := congrArg List.length hrest_eq
          have h2 := congrArg List.length hr0_eq
          simp only [List.length_cons, List.length_append, List.length_replicate] at hlen h1 h2
          omega
        refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [ha_le1, ↓reduceIte, Finset.mem_image]
        refine ⟨0 :: (u0 ++ rs.flatten).map shiftDown, ?_, ?_⟩
        · rw [mem_wordFinset]
          have hlen_u : (u0 ++ rs.flatten).length = k - a := by
            have h1 := congrArg List.length hrest_eq
            have h2 := congrArg List.length hr0_eq
            simp only [List.length_cons, List.length_append, List.length_replicate] at hlen h1 h2 ⊢
            omega
          refine ⟨by simp only [List.length_cons, List.length_map, hlen_u], fun x hx => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
              have hy_rest : y ∈ rest := by
                rw [← hrest_eq, ← hr0_eq, List.append_assoc]
                exact List.mem_append_right _ hy
              have := hle y (List.mem_cons_of_mem 0 hy_rest)
              unfold shiftDown; cases y <;> simp <;> omega
          · rw [List.count_cons_self]
            have : ((u0 ++ rs.flatten).map shiftDown).count 0 = 0 := by
              refine List.count_eq_zero.mpr fun h0 => ?_
              rcases List.mem_map.mp h0 with ⟨y, hy, hy0⟩
              have := hup_ge2 y hy; unfold shiftDown at hy0; cases y <;> simp at hy0 <;> omega
            omega
          · rw [← listFlattened_map_shiftUp]
            have hfl_up : listFlattened false wl (0 :: (u0 ++ rs.flatten)) := by
              rw [← List.cons_append]
              rw [listFlattened_iff_runHeads_pairwise, hsr_up]
              simpa [runHeads] using hhd
            have hmap : (0 :: (u0 ++ rs.flatten).map shiftDown).map shiftUp = 0 :: (u0 ++ rs.flatten) := by
              simp only [List.map_cons, shiftUp, ↓reduceIte]
              rw [hup_shift]
            rw [hmap]
            exact hfl_up
        · simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons, hup_shift, List.cons_append]
          rw [← List.append_assoc, hr0_eq, hrest_eq]
      · rintro ⟨a, ha, hw⟩
        rw [Finset.mem_range] at ha
        split_ifs at hw with ha1
        · rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
          rw [mem_wordFinset] at hw'
          rcases wordFinset_starts_zero (by omega : 1 ≤ 1) (mem_wordFinset.mpr hw') with ⟨rest', rfl⟩
          simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons]
          have h0rest' : rest'.count 0 = 0 := by
            have := hw'.2.2.1; rw [List.count_cons_self] at this; omega
          have hmap_ge2 : ∀ x ∈ rest'.map shiftUp, 2 ≤ x := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have hy_pos : 1 ≤ y := by
              by_contra h0; have hy0 : y = 0 := (by omega); subst hy0
              exact absurd hy (List.count_eq_zero.mp h0rest')
            unfold shiftUp; cases y <;> simp <;> omega
          have hfl_up : listFlattened false wl (0 :: rest'.map shiftUp) := by
            have := (listFlattened_map_shiftUp false wl (0 :: rest')).mpr hw'.2.2.2
            simpa [shiftUp] using this
          rcases splitRuns_cons_shape false 0 (rest'.map shiftUp) with ⟨u0, rs, hrs⟩
          have hmem0 := splitRuns_mem false (0 :: rest'.map shiftUp)
          have hbrk0 := splitRuns_breaks false (0 :: rest'.map shiftUp)
          have hhd0 := (listFlattened_iff_runHeads_pairwise false wl (0 :: rest'.map shiftUp)).mp hfl_up
          have hfl0 : ((0 :: u0) :: rs).flatten = 0 :: rest'.map shiftUp := by rw [← hrs, splitRuns_flatten]
          rw [hrs] at hmem0 hbrk0 hhd0
          have hrest_eq : u0 ++ rs.flatten = rest'.map shiftUp := by
            simp only [List.flatten_cons, List.cons_append] at hfl0
            exact (List.cons.inj hfl0).2
          have hmem_a : ∀ r ∈ (0 :: List.replicate a 1 ++ u0) :: rs,
              r ≠ [] ∧ r.Pairwise (natInc false) := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrrs
            · refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.cons_append, List.pairwise_cons]
              refine ⟨fun x hx => ?_, ?_⟩
              · rcases List.mem_append.mp hx with hxr | hxu
                · rw [List.mem_replicate] at hxr; simp [natInc]; omega
                · have := hmap_ge2 x (hrest_eq ▸ List.mem_append_left _ hxu); simp [natInc]; omega
              · rw [List.pairwise_append]
                refine ⟨?_, (List.pairwise_cons.mp (hmem0 (0 :: u0) (by simp)).2).2, fun x hx y hy => ?_⟩
                · cases a with
                  | zero => simp
                  | succ a' =>
                    have : a' = 0 := by omega
                    subst this; simp
                · rw [List.mem_replicate] at hx
                  have := hmap_ge2 y (hrest_eq ▸ List.mem_append_left _ hy)
                  simp [natInc]; omega
            · exact hmem0 r (by simp [hrrs])
          have hbrk_a : runsBreak false ((0 :: List.replicate a 1 ++ u0) :: rs) := by
            cases rs with
            | nil => simp [runsBreak]
            | cons r1 rs' =>
              simp only [runsBreak] at hbrk0 ⊢
              refine ⟨?_, hbrk0.2⟩
              rcases hbrk0.1 with ⟨h1, h2, hnb⟩
              have hr1_ge2 : 2 ≤ r1.head h2 := hmap_ge2 _ (hrest_eq ▸
                List.mem_append_right _ (List.mem_flatten.mpr ⟨r1, List.mem_cons_self, List.head_mem h2⟩))
              have hu0_ne : u0 ≠ [] := by
                intro hu00; subst hu00; simp [natInc] at hnb; omega
              refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
              have hl1 : (0 :: List.replicate a 1 ++ u0).getLast (List.cons_ne_nil _ _) = u0.getLast hu0_ne :=
                List.getLast_append_of_ne_nil _ hu0_ne
              have hl2 : (0 :: u0).getLast h1 = u0.getLast hu0_ne := List.getLast_cons hu0_ne
              rw [hl1, ← hl2]; exact hnb
          have hsr_a : splitRuns false (0 :: List.replicate a 1 ++ rest'.map shiftUp) =
              (0 :: List.replicate a 1 ++ u0) :: rs := by
            have h := splitRuns_of_valid false _ hmem_a hbrk_a
            simpa [List.flatten_cons, List.append_assoc, hrest_eq] using h
          refine ⟨⟨by simp at hw' ⊢; omega, fun x hx => ?_, ?_, ?_⟩, ?_⟩
          · rcases List.mem_append.mp hx with hx1 | hx2
            · rcases List.mem_cons.mp hx1 with rfl | hxr
              · omega
              · rw [List.mem_replicate] at hxr; omega
            · rcases List.mem_map.mp hx2 with ⟨y, hy, rfl⟩
              have := hw'.2.1 y (List.mem_cons_of_mem 0 hy)
              unfold shiftUp; cases y <;> simp <;> omega
          · rw [List.cons_append, List.count_cons_self, List.count_append]
            have h0r : (List.replicate a 1).count 0 = 0 := List.count_eq_zero.mpr (by simp)
            have h0m : (rest'.map shiftUp).count 0 = 0 :=
              List.count_eq_zero.mpr fun h => by have := hmap_ge2 0 h; omega
            omega
          · rw [listFlattened_iff_runHeads_pairwise, hsr_a]
            simpa [runHeads] using hhd0
          · unfold hasOneRun
            rw [hsr_a]
            cases rs with
            | nil => simp
            | cons r1 rs' =>
              cases r1 with
              | nil => simp
              | cons c rc =>
                have hc_ge2 : 2 ≤ c := hmap_ge2 c (hrest_eq ▸
                  List.mem_append_right _ (List.mem_flatten.mpr ⟨c :: rc, List.mem_cons_self, List.mem_cons_self⟩))
                cases c with
                | zero => omega
                | succ c' =>
                  cases c' with
                  | zero => omega
                  | succ _ => simp
        · simp at hw
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha1
      · rw [one_mul]
        apply Finset.card_image_of_injOn
        intro w1 hw1 w2 hw2 heq
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw1 with ⟨r1, rfl⟩
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hw2 with ⟨r2, rfl⟩
        simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons, List.cons_append,
          List.cons.injEq, true_and] at heq
        exact congrArg (0 :: ·) (List.map_injective_iff.mpr shiftUp_injective (List.append_cancel_left heq))
      · simp
    · intro a1 ha1 a2 ha2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      split_ifs at hw1 with h1
      · split_ifs at hw2 with h2
        · rcases Finset.mem_image.mp hw1 with ⟨w1, hmem1, rfl⟩
          rcases Finset.mem_image.mp hw2 with ⟨w2, hmem2, heq⟩
          rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hmem1 with ⟨r1, rfl⟩
          rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hmem2 with ⟨r2, rfl⟩
          simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons, List.cons_append,
            List.cons.injEq, true_and] at heq
          have hcnt1 : ∀ (a : ℕ) (r : List ℕ), (List.replicate a 1 ++ r.map shiftUp).count 1 = a := by
            intro a r
            rw [List.count_append, List.count_replicate_self]
            have : (r.map shiftUp).count 1 = 0 := List.count_eq_zero.mpr fun h => by
              rcases List.mem_map.mp h with ⟨y, _, hy⟩
              unfold shiftUp at hy; cases y <;> simp at hy
            omega
          have hc1 := hcnt1 a1 r1
          have hc2 := hcnt1 a2 r2
          have hce := congrArg (List.count 1) heq.symm
          omega
        · simp at hw2
      · simp at hw1
  · -- Part 2: second run has head 1
    let targetFinset : ℕ → Finset (List ℕ) := fun m =>
      if wl then startOneFinset m t
      else if m = 0 then ∅ else wordFinset (m - 1) t 1 false false
    let mapFn : List ℕ × List ℕ → List ℕ := fun p =>
      0 :: p.1 ++ (if wl then p.2 else 1 :: (p.2.map shiftUp).tail)
    have hbi : ((wordFinset k (t + 1) 1 false wl).filter (fun w => hasOneRun w)).card =
        ((Finset.range (k + 1)).biUnion fun i =>
          if i = 0 then ∅
          else ((incWords false (t + 1) i) ×ˢ targetFinset (k - i)).image mapFn).card := by
      congr 1
      ext w
      rw [Finset.mem_filter, mem_wordFinset, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hlen, hle, hcnt, hflat⟩, hhas⟩
        rcases wordFinset_starts_zero (by omega : 1 ≤ 1)
          (mem_wordFinset.mpr ⟨hlen, hle, hcnt, hflat⟩) with ⟨rest, rfl⟩
        rcases splitRuns_cons_shape false 0 rest with ⟨v0, rs, hrs⟩
        unfold hasOneRun at hhas
        rw [hrs] at hhas
        cases rs with
        | nil => simp at hhas
        | cons r1 rs' =>
          cases r1 with
          | nil => simp at hhas
          | cons b r1' =>
            cases b with
            | zero => simp at hhas
            | succ b' =>
              cases b' with
              | succ _ => simp at hhas
              | zero =>
                have hmem := splitRuns_mem false (0 :: rest)
                have hbrk := splitRuns_breaks false (0 :: rest)
                have hhd := (listFlattened_iff_runHeads_pairwise false wl (0 :: rest)).mp hflat
                have hfl : ((0 :: v0) :: (1 :: r1') :: rs').flatten = 0 :: rest := by
                  rw [← hrs, splitRuns_flatten]
                rw [hrs] at hmem hbrk hhd
                have hrest_eq : v0 ++ ((1 :: r1') :: rs').flatten = rest := by
                  simp only [List.flatten_cons, List.cons_append] at hfl
                  exact (List.cons.inj hfl).2
                have h0rest : rest.count 0 = 0 := by rw [List.count_cons_self] at hcnt; omega
                have hv0_ne : v0 ≠ [] := by
                  intro hv00; subst hv00
                  rcases hbrk.1 with ⟨_, _, hnb⟩
                  simp [natInc] at hnb
                have hv0_pos : 0 < v0.length := List.length_pos_of_ne_nil hv0_ne
                have hv0_le_k : v0.length ≤ k := by
                  have := congrArg List.length hrest_eq
                  simp at hlen this; omega
                have hv0_mem : v0 ∈ incWords false (t + 1) v0.length := by
                  rw [mem_incWords]
                  refine ⟨rfl, fun x hx => ⟨?_, hle x (List.mem_cons_of_mem 0 (hrest_eq ▸ List.mem_append_left _ hx))⟩,
                    (List.pairwise_cons.mp (hmem (0 :: v0) (by simp)).2).2⟩
                  by_contra h0; have hx0 : x = 0 := (by omega); subst hx0
                  exact absurd (hrest_eq ▸ List.mem_append_left _ hx) (List.count_eq_zero.mp h0rest)
                let z := ((1 :: r1') :: rs').flatten
                have hsr_z : splitRuns false z = (1 :: r1') :: rs' :=
                  splitRuns_of_valid false _ (fun r hr => hmem r (by simp [hr])) hbrk.2
                have hz_len : z.length = k - v0.length := by
                  have := congrArg List.length hrest_eq
                  simp [z] at hlen this ⊢; omega
                refine ⟨v0.length, Finset.mem_range.mpr (by omega), ?_⟩
                simp only [show v0.length ≠ 0 by omega, ↓reduceIte, Finset.mem_image]
                cases wl with
                | true =>
                  refine ⟨(v0, z), ?_, by simp only [mapFn, ↓reduceIte, z, List.cons_append, hrest_eq]⟩
                  rw [Finset.mem_product]
                  refine ⟨hv0_mem, ?_⟩
                  simp only [targetFinset, ↓reduceIte, mem_startOneFinset]
                  refine ⟨hz_len, fun x hx => ⟨?_, hle x (List.mem_cons_of_mem 0 (hrest_eq ▸ List.mem_append_right _ hx))⟩,
                    ⟨r1' ++ rs'.flatten, by simp [z]⟩, ?_⟩
                  · by_contra h0; have hx0 : x = 0 := (by omega); subst hx0
                    exact absurd (hrest_eq ▸ List.mem_append_right _ hx) (List.count_eq_zero.mp h0rest)
                  · rw [listFlattened_iff_runHeads_pairwise, hsr_z]
                    exact (List.pairwise_cons.mp hhd).2
                | false =>
                  have hki_pos : 1 ≤ k - v0.length := by
                    have : 1 ≤ z.length := by simp [z]
                    omega
                  have hrest_z_ge2 : ∀ x ∈ r1' ++ rs'.flatten, 2 ≤ x := by
                    intro x hx
                    rcases List.mem_append.mp hx with hxr1 | hxrs'
                    · have h1x : 1 < x := (List.pairwise_cons.mp (hmem (1 :: r1') (by simp)).2).1 x hxr1
                      omega
                    · rw [List.mem_flatten] at hxrs'
                      rcases hxrs' with ⟨r, hrrs', hxr⟩
                      rcases hmem r (by simp [hrrs']) with ⟨hrne, hrpw⟩
                      cases r with
                      | nil => exact absurd rfl hrne
                      | cons c rc =>
                        have hcx := run_head_le_mem hrpw hxr
                        simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd
                        have h1c : 1 < c := hhd.2.1 c (List.mem_map.mpr ⟨c :: rc, hrrs', rfl⟩)
                        omega
                  have hmem_z0 : ∀ r ∈ (0 :: r1') :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
                    intro r hr
                    rcases List.mem_cons.mp hr with rfl | hrrs'
                    · refine ⟨List.cons_ne_nil _ _, ?_⟩
                      rw [List.pairwise_cons]
                      refine ⟨fun x hx => by have := hrest_z_ge2 x (List.mem_append_left _ hx); simp [natInc]; omega,
                        (List.pairwise_cons.mp (hmem (1 :: r1') (by simp)).2).2⟩
                    · exact hmem r (by simp [hrrs'])
                  have hbrk_z0 : runsBreak false ((0 :: r1') :: rs') := by
                    cases rs' with
                    | nil => simp [runsBreak]
                    | cons r2 rs'' =>
                      simp only [runsBreak] at hbrk ⊢
                      refine ⟨?_, hbrk.2.2⟩
                      rcases hbrk.2.1 with ⟨h1, h2, hnb⟩
                      have hr2_ge2 : 2 ≤ r2.head h2 := hrest_z_ge2 _ (List.mem_append_right _
                        (List.mem_flatten.mpr ⟨r2, List.mem_cons_self, List.head_mem h2⟩))
                      have hr1'_ne : r1' ≠ [] := by
                        intro h0; subst h0; simp [natInc] at hnb; omega
                      refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
                      have hl1 : (0 :: r1').getLast (List.cons_ne_nil _ _) = r1'.getLast hr1'_ne := List.getLast_cons hr1'_ne
                      have hl2 : (1 :: r1').getLast h1 = r1'.getLast hr1'_ne := List.getLast_cons hr1'_ne
                      rw [hl1, ← hl2]; exact hnb
                  have hsr_z0 : splitRuns false (0 :: r1' ++ rs'.flatten) = (0 :: r1') :: rs' := by
                    have h := splitRuns_of_valid false _ hmem_z0 hbrk_z0
                    simpa [List.flatten_cons] using h
                  have hflat_z0 : listFlattened false false (0 :: r1' ++ rs'.flatten) := by
                    rw [listFlattened_iff_runHeads_pairwise, hsr_z0]
                    simp only [runHeads, List.map_cons, List.pairwise_cons] at hhd ⊢
                    refine ⟨fun x hx => ?_, hhd.2.2⟩
                    have h1x : 1 < x := hhd.2.1 x hx
                    simp [natInc]; omega
                  have hshift_z : ((r1' ++ rs'.flatten).map shiftDown).map shiftUp = r1' ++ rs'.flatten := by
                    rw [List.map_map]
                    trans (r1' ++ rs'.flatten).map id
                    · exact List.map_congr_left fun x hx => shiftUp_shiftDown (by have := hrest_z_ge2 x hx; omega)
                    · exact List.map_id _
                  refine ⟨(v0, 0 :: (r1' ++ rs'.flatten).map shiftDown), ?_, ?_⟩
                  · rw [Finset.mem_product]
                    refine ⟨hv0_mem, ?_⟩
                    simp only [targetFinset, Bool.false_eq_true, ↓reduceIte,
                      show k - v0.length ≠ 0 by omega, mem_wordFinset]
                    refine ⟨by simp only [z, List.flatten_cons, List.length_cons, List.length_append, List.length_map] at hz_len ⊢; omega, fun x hx => ?_, ?_, ?_⟩
                    · rcases List.mem_cons.mp hx with rfl | hx'
                      · omega
                      · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
                        have hyz : y ∈ z := by simp [z, hy]
                        have := hle y (List.mem_cons_of_mem 0 (hrest_eq ▸ List.mem_append_right _ hyz))
                        unfold shiftDown; cases y <;> simp <;> omega
                    · rw [List.count_cons_self]
                      have : ((r1' ++ rs'.flatten).map shiftDown).count 0 = 0 := by
                        refine List.count_eq_zero.mpr fun h0 => ?_
                        rcases List.mem_map.mp h0 with ⟨y, hy, hy0⟩
                        have := hrest_z_ge2 y hy; unfold shiftDown at hy0; cases y <;> simp at hy0 <;> omega
                      omega
                    · rw [← listFlattened_map_shiftUp]
                      have hflat_z0' : listFlattened false false (0 :: (r1' ++ rs'.flatten)) := by
                        rwa [← List.cons_append]
                      have hmap : (0 :: (r1' ++ rs'.flatten).map shiftDown).map shiftUp = 0 :: (r1' ++ rs'.flatten) := by
                        simp only [List.map_cons, shiftUp, ↓reduceIte]
                        rw [hshift_z]
                      rw [hmap]
                      exact hflat_z0'
                  · simp only [mapFn, Bool.false_eq_true, ↓reduceIte, List.map_cons, shiftUp,
                      List.tail_cons, hshift_z, List.cons_append]
                    have hz_eq : 1 :: (r1' ++ rs'.flatten) = z := by simp [z]
                    rw [hz_eq, hrest_eq]
      · rintro ⟨i, hi, hw⟩
        rw [Finset.mem_range] at hi
        split_ifs at hw with hi0
        · simp at hw
        · rcases Finset.mem_image.mp hw with ⟨⟨v0, w2⟩, hmem_p, rfl⟩
          rw [Finset.mem_product, mem_incWords] at hmem_p
          rcases hmem_p with ⟨⟨hv_len, hv_bd, hv_pw⟩, hw2⟩
          have hv_ne : v0 ≠ [] := by intro h; simp [h] at hv_len; omega
          -- Build z = if wl then w2 else 1 :: (w2.map shiftUp).tail
          let z := if wl then w2 else 1 :: (w2.map shiftUp).tail
          have hz_props : z.length = k - i ∧ (∀ x ∈ z, 1 ≤ x ∧ x ≤ t + 1) ∧
              (∃ r, z = 1 :: r) ∧ listFlattened false wl z := by
            cases wl
            · simp only [targetFinset, Bool.false_eq_true, ↓reduceIte] at hw2
              split_ifs at hw2 with hki0
              · simp at hw2
              · rw [mem_wordFinset] at hw2
                rcases wordFinset_starts_zero (by omega : 1 ≤ 1) (mem_wordFinset.mpr hw2) with ⟨rest2, rfl⟩
                simp only [z, Bool.false_eq_true, ↓reduceIte, List.map_cons, shiftUp, List.tail_cons]
                have h0r2 : rest2.count 0 = 0 := by
                  have := hw2.2.2.1; rw [List.count_cons_self] at this; omega
                have hm2_ge2 : ∀ x ∈ rest2.map shiftUp, 2 ≤ x := by
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
                  have : 1 ≤ y := by
                    by_contra h0; have hy0 : y = 0 := (by omega); subst hy0
                    exact absurd hy (List.count_eq_zero.mp h0r2)
                  unfold shiftUp; cases y <;> simp <;> omega
                have hfl_up : listFlattened false false (0 :: rest2.map shiftUp) := by
                  have := (listFlattened_map_shiftUp false false (0 :: rest2)).mpr hw2.2.2.2
                  simpa [shiftUp] using this
                rcases splitRuns_cons_shape false 0 (rest2.map shiftUp) with ⟨u1, rs', hrs'⟩
                have hm0 := splitRuns_mem false (0 :: rest2.map shiftUp)
                have hb0 := splitRuns_breaks false (0 :: rest2.map shiftUp)
                have hh0 := (listFlattened_iff_runHeads_pairwise false false (0 :: rest2.map shiftUp)).mp hfl_up
                have hfl0 : ((0 :: u1) :: rs').flatten = 0 :: rest2.map shiftUp := by rw [← hrs', splitRuns_flatten]
                rw [hrs'] at hm0 hb0 hh0
                have hr2_eq : u1 ++ rs'.flatten = rest2.map shiftUp := by
                  simp only [List.flatten_cons, List.cons_append] at hfl0
                  exact (List.cons.inj hfl0).2
                have hm1 : ∀ r ∈ (1 :: u1) :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hrrs'
                  · refine ⟨List.cons_ne_nil _ _, ?_⟩
                    rw [List.pairwise_cons]
                    refine ⟨fun x hx => by have := hm2_ge2 x (hr2_eq ▸ List.mem_append_left _ hx); simp [natInc]; omega,
                      (List.pairwise_cons.mp (hm0 (0 :: u1) (by simp)).2).2⟩
                  · exact hm0 r (by simp [hrrs'])
                have hb1 : runsBreak false ((1 :: u1) :: rs') := by
                  cases rs' with
                  | nil => simp [runsBreak]
                  | cons r2 rs'' =>
                    simp only [runsBreak] at hb0 ⊢
                    refine ⟨?_, hb0.2⟩
                    rcases hb0.1 with ⟨h1, h2, hnb⟩
                    have hr2_ge2 : 2 ≤ r2.head h2 := hm2_ge2 _ (hr2_eq ▸
                      List.mem_append_right _ (List.mem_flatten.mpr ⟨r2, List.mem_cons_self, List.head_mem h2⟩))
                    have hu1_ne : u1 ≠ [] := by intro h0; subst h0; simp [natInc] at hnb; omega
                    refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
                    have hl1 : (1 :: u1).getLast (List.cons_ne_nil _ _) = u1.getLast hu1_ne := List.getLast_cons hu1_ne
                    have hl2 : (0 :: u1).getLast h1 = u1.getLast hu1_ne := List.getLast_cons hu1_ne
                    rw [hl1, ← hl2]; exact hnb
                have hsr1 : splitRuns false (1 :: rest2.map shiftUp) = (1 :: u1) :: rs' := by
                  have h := splitRuns_of_valid false _ hm1 hb1
                  simpa [List.flatten_cons, hr2_eq] using h
                refine ⟨by simp at hw2 ⊢; omega, fun x hx => ?_, ⟨rest2.map shiftUp, rfl⟩, ?_⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · omega
                  · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
                    have hy1 : 1 ≤ y := by
                      by_contra h0; have hy0 : y = 0 := (by omega); subst hy0
                      exact absurd hy (List.count_eq_zero.mp h0r2)
                    have hy2 := hw2.2.1 y (List.mem_cons_of_mem 0 hy)
                    unfold shiftUp; cases y <;> simp <;> omega
                · rw [listFlattened_iff_runHeads_pairwise, hsr1]
                  simp only [runHeads, List.map_cons, List.pairwise_cons] at hh0 ⊢
                  refine ⟨fun x hx => ?_, hh0.2⟩
                  rcases List.mem_map.mp hx with ⟨r, hrrs', rfl⟩
                  rcases hm0 r (by simp [hrrs']) with ⟨hrne, _⟩
                  cases r with
                  | nil => exact absurd rfl hrne
                  | cons c rc =>
                    have hc_ge2 : 2 ≤ c := hm2_ge2 c (hr2_eq ▸
                      List.mem_append_right _ (List.mem_flatten.mpr ⟨c :: rc, hrrs', List.mem_cons_self⟩))
                    simp [natInc]; omega
            · simp only [targetFinset, ↓reduceIte, mem_startOneFinset] at hw2
              simpa [z] using hw2
          rcases hz_props with ⟨hz_len, hz_bd, ⟨rz, hz_eq⟩, hz_flat⟩
          rcases splitRuns_cons_shape false 1 rz with ⟨r1', rs', hrs'⟩
          have hmemz := splitRuns_mem false z
          have hbrkz := splitRuns_breaks false z
          have hhdz := (listFlattened_iff_runHeads_pairwise false wl z).mp hz_flat
          have hflz : ((1 :: r1') :: rs').flatten = z := by rw [← hrs', hz_eq, splitRuns_flatten]
          rw [hz_eq, hrs'] at hmemz hbrkz hhdz
          have hmem_all : ∀ r ∈ (0 :: v0) :: (1 :: r1') :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrz
            · refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.pairwise_cons]
              exact ⟨fun x hx => by have := (hv_bd x hx).1; simp [natInc]; omega, hv_pw⟩
            · exact hmemz r hrz
          have hbrk_all : runsBreak false ((0 :: v0) :: (1 :: r1') :: rs') := by
            refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, hbrkz⟩
            have hlast_pos : 1 ≤ (0 :: v0).getLast (List.cons_ne_nil _ _) := by
              rw [List.getLast_cons hv_ne]
              exact (hv_bd _ (List.getLast_mem hv_ne)).1
            simp only [List.head_cons, natInc, Bool.false_eq_true, ↓reduceIte]
            omega
          have hsr_all : splitRuns false (mapFn (v0, w2)) = (0 :: v0) :: (1 :: r1') :: rs' := by
            have h := splitRuns_of_valid false _ hmem_all hbrk_all
            simpa [mapFn, z, List.flatten_cons, hflz] using h
          refine ⟨⟨by simp [mapFn, z, hv_len, hz_len]; omega, fun x hx => ?_, ?_, ?_⟩, ?_⟩
          · simp only [mapFn] at hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · rcases List.mem_cons.mp hx1 with rfl | hxv
              · omega
              · exact (hv_bd x hxv).2
            · exact (hz_bd x hx2).2
          · simp only [mapFn, List.cons_append, List.count_cons_self, List.count_append]
            have h0v : v0.count 0 = 0 := List.count_eq_zero.mpr fun h => by have := (hv_bd 0 h).1; omega
            have h0z : z.count 0 = 0 := List.count_eq_zero.mpr fun h => by have := (hz_bd 0 h).1; omega
            have h0z' : (if wl then w2 else 1 :: (w2.map shiftUp).tail).count 0 = 0 := h0z
            omega
          · rw [listFlattened_iff_runHeads_pairwise, hsr_all]
            simp only [runHeads, List.map_cons, List.pairwise_cons] at hhdz ⊢
            refine ⟨fun x hx => ?_, hhdz⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · cases wl <;> simp [natInc]
            · rcases List.mem_map.mp hx' with ⟨r, hrrs', rfl⟩
              rcases hmemz r (by simp [hrrs']) with ⟨hrne, _⟩
              cases r with
              | nil => exact absurd rfl hrne
              | cons c rc =>
                have hc_pos : 1 ≤ c := (hz_bd c (hflz ▸ List.mem_flatten.mpr ⟨c :: rc, by simp [hrrs'], List.mem_cons_self⟩)).1
                cases wl <;> simp [natInc] <;> omega
          · unfold hasOneRun
            rw [hsr_all]
            trivial
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        have hcard_tgt : (targetFinset (k - i)).card =
            if wl then (startOneFinset (k - i) t).card
            else if k - i = 0 then 0 else (wordFinset (k - i - 1) t 1 false false).card := by
          cases wl
          · simp only [targetFinset, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          · simp [targetFinset]
        rw [← hcard_tgt, ← Finset.card_product]
        apply Finset.card_image_of_injOn
        intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, Finset.mem_product, mem_incWords] at hp1 hp2
        simp only [mapFn, List.cons_append, List.cons.injEq, true_and] at heq
        have hlen_eq : p1.1.length = p2.1.length := by rw [hp1.1.1, hp2.1.1]
        rcases List.append_inj heq hlen_eq with ⟨h1, h2⟩
        have hp2_eq : p1.2 = p2.2 := by
          cases wl
          · simp only [targetFinset, Bool.false_eq_true, ↓reduceIte] at hp1 hp2
            simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h2
            split_ifs at hp1 hp2 with hki0
            · simp at hp1
            · rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp1.2 with ⟨r1, hr1⟩
              rcases wordFinset_starts_zero (by omega : 1 ≤ 1) hp2.2 with ⟨r2, hr2⟩
              rw [hr1, hr2] at h2 ⊢
              simp only [List.map_cons, shiftUp, ↓reduceIte, List.tail_cons] at h2
              exact congrArg (0 :: ·) (List.map_injective_iff.mpr shiftUp_injective h2)
          · simpa using h2
        exact Prod.ext h1 hp2_eq
    · intro i1 hi1 i2 hi2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      split_ifs at hw1 with h01
      · simp at hw1
      · split_ifs at hw2 with h02
        · simp at hw2
        · rcases Finset.mem_image.mp hw1 with ⟨⟨v1, w1⟩, hp1, rfl⟩
          rcases Finset.mem_image.mp hw2 with ⟨⟨v2, w2⟩, hp2, heq⟩
          rw [Finset.mem_product, mem_incWords] at hp1 hp2
          -- Compare the length of the first run of splitRuns false (mapFn ...)
          have hfirst_len : ∀ (v w' : List ℕ) (i : ℕ),
              v ∈ incWords false (t + 1) i → i ≠ 0 → w' ∈ targetFinset (k - i) →
              match splitRuns false (mapFn (v, w')) with
              | r0 :: _ => r0.length = i + 1
              | [] => False := by
            intro v w' i hv hi' hw'
            rw [mem_incWords] at hv
            have hv_ne : v ≠ [] := by intro h; simp [h] at hv; omega
            let z := if wl then w' else 1 :: (w'.map shiftUp).tail
            have hz1 : ∃ rz, z = 1 :: rz := by
              cases wl
              · exact ⟨(w'.map shiftUp).tail, rfl⟩
              · simp only [targetFinset, ↓reduceIte, mem_startOneFinset] at hw'
                exact hw'.2.2.1
            rcases hz1 with ⟨rz, hzeq⟩
            rcases splitRuns_cons_shape false 1 rz with ⟨r1', rs', hrs'⟩
            have hmemz := splitRuns_mem false z
            have hbrkz := splitRuns_breaks false z
            have hflz : ((1 :: r1') :: rs').flatten = z := by rw [← hrs', hzeq, splitRuns_flatten]
            rw [hzeq, hrs'] at hmemz hbrkz
            have hmem_all : ∀ r ∈ (0 :: v) :: (1 :: r1') :: rs', r ≠ [] ∧ r.Pairwise (natInc false) := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hrz
              · refine ⟨List.cons_ne_nil _ _, ?_⟩
                rw [List.pairwise_cons]
                exact ⟨fun x hx => by have := (hv.2.1 x hx).1; simp [natInc]; omega, hv.2.2⟩
              · exact hmemz r hrz
            have hbrk_all : runsBreak false ((0 :: v) :: (1 :: r1') :: rs') := by
              refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩, hbrkz⟩
              have hlast_pos : 1 ≤ (0 :: v).getLast (List.cons_ne_nil _ _) := by
                rw [List.getLast_cons hv_ne]
                exact (hv.2.1 _ (List.getLast_mem hv_ne)).1
              simp only [List.head_cons, natInc, Bool.false_eq_true, ↓reduceIte]; omega
            have hsr : splitRuns false (mapFn (v, w')) = (0 :: v) :: (1 :: r1') :: rs' := by
              have h := splitRuns_of_valid false _ hmem_all hbrk_all
              simpa [mapFn, z, List.flatten_cons, hflz] using h
            rw [hsr]; simp [hv.1]
          have hfl1 := hfirst_len v1 w1 i1 (mem_incWords.mpr hp1.1) h01 hp1.2
          have hfl2 := hfirst_len v2 w2 i2 (mem_incWords.mpr hp2.1) h02 hp2.2
          rw [heq] at hfl2
          cases hsr12 : splitRuns false (mapFn (v1, w1)) with
          | nil => rw [hsr12] at hfl1; exact hfl1
          | cons r0 _ =>
            rw [hsr12] at hfl1 hfl2
            omega

private lemma genPoly_wordCount_false_j1 (D t : ℕ) (wl : Bool) :
    polyEqMod D (genPoly D (fun k => wordCount k t 1 false wl))
      (fubiniKernel D t 1 false wl) := by
  let x : Polynomial ℤ := Polynomial.X
  let q := 1 + x
  induction t with
  | zero =>
    have h0 := genPoly_wordCount_t0 D false wl
    cases wl <;> simpa [fubiniKernel, q, x] using h0
  | succ t ih =>
    have hpart1 : polyEqMod D
        (genPoly D (fun k => ∑ a ∈ Finset.range (k + 1),
          (if a ≤ 1 then 1 else 0) * wordCount (k - a) t 1 false wl))
        (q * genPoly D (fun k => wordCount k t 1 false wl)) := by
      have hm := genPoly_mul_of_conv D (fun a => if a ≤ 1 then 1 else 0)
        (fun m => wordCount m t 1 false wl) _ (fun _ _ => rfl)
      exact polyEqMod_trans hm (polyEqMod_mul (genPoly_zero_one D) (polyEqMod_refl D _))
    cases wl with
    | true =>
      -- First derive startOneCount generating function
      have hso_shift := genPoly_shift_X D (fun k => wordCount k t 1 false true)
      have hso_step : polyEqMod D
          (genPoly D (fun i => if i = 0 then 0 else (incWords false t (i - 1)).card))
          (x * q ^ t) :=
        polyEqMod_trans (genPoly_shift_X D (fun m => (incWords false t m).card))
          (polyEqMod_mul (polyEqMod_refl D x) (genPoly_incWords_false D t))
      have hso_conv := genPoly_mul_of_conv D
        (fun i => if i = 0 then 0 else (incWords false t (i - 1)).card)
        (fun m => startOneCount m t) _ (fun _ _ => rfl)
      have hso_add := genPoly_add D
        (fun k => if k = 0 then 0 else wordCount (k - 1) t 1 false true)
        (fun k => ∑ i ∈ Finset.range (k + 1),
          (if i = 0 then 0 else (incWords false t (i - 1)).card) * startOneCount (k - i) t)
        (fun k => startOneCount k t) (fun k _ => startOneCount_rec t k)
      have hso_rec : polyEqMod D (genPoly D (fun k => startOneCount k t))
          (x * genPoly D (fun k => wordCount k t 1 false true) +
            (x * q ^ t) * genPoly D (fun k => startOneCount k t)) :=
        polyEqMod_trans hso_add (polyEqMod_add hso_shift
          (polyEqMod_trans hso_conv (polyEqMod_mul hso_step (polyEqMod_refl D _))))
      have hso_1u : polyEqMod D
          ((1 - x * q ^ t) * genPoly D (fun k => startOneCount k t))
          (x * genPoly D (fun k => wordCount k t 1 false true)) := by
        intro k hk
        have hk' := hso_rec k hk
        have hring : (1 - x * q ^ t) * genPoly D (fun k => startOneCount k t) =
            genPoly D (fun k => startOneCount k t) -
              (x * q ^ t) * genPoly D (fun k => startOneCount k t) := by ring
        rw [hring, Polynomial.coeff_sub]
        rw [Polynomial.coeff_add] at hk'
        omega
      have hu0 : (x * q ^ t).coeff 0 = 0 := by simp [x]
      have hso_poly : polyEqMod D (genPoly D (fun k => startOneCount k t))
          (fubiniGeometric D (x * q ^ t) * (x * genPoly D (fun k => wordCount k t 1 false true))) :=
        polyEqMod_eq_geom hu0 hso_1u
      -- Combine Part 1 + Part 2
      have hpart2_conv := genPoly_mul_of_conv D
        (fun i => if i = 0 then 0 else (incWords false (t + 1) i).card)
        (fun m => startOneCount m t) _ (fun _ _ => rfl)
      have hpart2 : polyEqMod D
          (genPoly D (fun k => ∑ i ∈ Finset.range (k + 1),
            (if i = 0 then 0 else (incWords false (t + 1) i).card) * startOneCount (k - i) t))
          ((q ^ (t + 1) - 1) * (fubiniGeometric D (x * q ^ t) *
            (x * genPoly D (fun k => wordCount k t 1 false true)))) :=
        polyEqMod_trans hpart2_conv
          (polyEqMod_mul (genPoly_nonempty_incWords_false D (t + 1)) hso_poly)
      have htot := genPoly_add D
        (fun k => ∑ a ∈ Finset.range (k + 1), (if a ≤ 1 then 1 else 0) * wordCount (k - a) t 1 false true)
        (fun k => ∑ i ∈ Finset.range (k + 1), (if i = 0 then 0 else (incWords false (t + 1) i).card) * startOneCount (k - i) t)
        (fun k => wordCount k (t + 1) 1 false true)
        (fun k _ => by simpa using wordCount_false_rec t true k)
      have hcomb : polyEqMod D (genPoly D (fun k => wordCount k (t + 1) 1 false true))
          ((q + (q ^ (t + 1) - 1) * x * fubiniGeometric D (x * q ^ t)) *
            genPoly D (fun k => wordCount k t 1 false true)) := by
        have h1 := polyEqMod_trans htot (polyEqMod_add hpart1 hpart2)
        have hring : q * genPoly D (fun k => wordCount k t 1 false true) +
            (q ^ (t + 1) - 1) * (fubiniGeometric D (x * q ^ t) *
              (x * genPoly D (fun k => wordCount k t 1 false true))) =
            (q + (q ^ (t + 1) - 1) * x * fubiniGeometric D (x * q ^ t)) *
              genPoly D (fun k => wordCount k t 1 false true) := by ring
        rwa [hring] at h1
      have hfinal := polyEqMod_trans hcomb (polyEqMod_mul (polyEqMod_ft_step D t) ih)
      have hk_eq : fubiniGeometric D (x * q ^ t) * fubiniKernel D t 1 false true =
          fubiniKernel D (t + 1) 1 false true := by
        simp only [fubiniKernel, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, zero_mul, pow_zero,
          one_mul, Finset.prod_range_succ]
        dsimp only [q, x]
        ring
      rwa [hk_eq] at hfinal
    | false =>
      have hpart2_conv := genPoly_mul_of_conv D
        (fun i => if i = 0 then 0 else (incWords false (t + 1) i).card)
        (fun m => if m = 0 then 0 else wordCount (m - 1) t 1 false false) _ (fun _ _ => rfl)
      have hpart2 : polyEqMod D
          (genPoly D (fun k => ∑ i ∈ Finset.range (k + 1),
            (if i = 0 then 0 else (incWords false (t + 1) i).card) *
              (if k - i = 0 then 0 else wordCount (k - i - 1) t 1 false false)))
          ((q ^ (t + 1) - 1) * (x * genPoly D (fun k => wordCount k t 1 false false))) :=
        polyEqMod_trans hpart2_conv
          (polyEqMod_mul (genPoly_nonempty_incWords_false D (t + 1))
            (genPoly_shift_X D (fun m => wordCount m t 1 false false)))
      have htot := genPoly_add D
        (fun k => ∑ a ∈ Finset.range (k + 1), (if a ≤ 1 then 1 else 0) * wordCount (k - a) t 1 false false)
        (fun k => ∑ i ∈ Finset.range (k + 1), (if i = 0 then 0 else (incWords false (t + 1) i).card) *
          (if k - i = 0 then 0 else wordCount (k - i - 1) t 1 false false))
        (fun k => wordCount k (t + 1) 1 false false)
        (fun k _ => by simpa using wordCount_false_rec t false k)
      have hcomb : polyEqMod D (genPoly D (fun k => wordCount k (t + 1) 1 false false))
          ((1 + x * q ^ (t + 1)) * genPoly D (fun k => wordCount k t 1 false false)) := by
        have h1 := polyEqMod_trans htot (polyEqMod_add hpart1 hpart2)
        have hring : q * genPoly D (fun k => wordCount k t 1 false false) +
            (q ^ (t + 1) - 1) * (x * genPoly D (fun k => wordCount k t 1 false false)) =
            (1 + x * q ^ (t + 1)) * genPoly D (fun k => wordCount k t 1 false false) := by
          dsimp only [q]; ring
        rwa [hring] at h1
      have hfinal := polyEqMod_trans hcomb (polyEqMod_mul (polyEqMod_refl D _) ih)
      have hk_eq : (1 + x * q ^ (t + 1)) * fubiniKernel D t 1 false false =
          fubiniKernel D (t + 1) 1 false false := by
        simp only [fubiniKernel, Bool.false_eq_true, ↓reduceIte, Finset.prod_range_succ]
        dsimp only [q, x]
        ring
      rwa [hk_eq] at hfinal

-- Unified generating function theorem for all j ≥ 1, all (wr, wl)

private lemma wordCount_eq_kernel_coeff (D t j : ℕ) (hj : 1 ≤ j) (wr wl : Bool) :
    (wordCount D t j wr wl : ℤ) = (fubiniKernel D t j wr wl).coeff D := by
  have hpoly : polyEqMod D (genPoly D (fun k => wordCount k t j wr wl))
      (fubiniKernel D t j wr wl) := by
    cases wr with
    | true =>
      cases wl with
      | true =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
        clear hj
        induction m with
        | zero => simpa using genPoly_wordCount_true_j1 D t true
        | succ m ih =>
          have hconv := genPoly_mul_of_conv D (fun i => (incWords true t i).card)
            (fun r => wordCount r t (m + 1) true true)
            (fun k => wordCount k t (m + 2) true true)
            (fun k _ => wordCount_weakLeaders_succ true t (m + 1) (by omega) k)
          have hstep := polyEqMod_trans hconv (polyEqMod_mul (genPoly_incWords_true D t) ih)
          have hk : (fubiniGeometric D Polynomial.X) ^ t * fubiniKernel D t (m + 1) true true =
              fubiniKernel D t (m + 2) true true := by
            simp only [fubiniKernel, ↓reduceIte]
            rw [← mul_assoc, ← pow_add]
            congr 2
            ring
          rwa [hk] at hstep
      | false =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
        clear hj
        induction m with
        | zero => simpa using genPoly_wordCount_true_j1 D t false
        | succ m ih =>
          have heq : polyEqMod D (genPoly D (fun k => wordCount k t (m + 2) true false))
              (genPoly D (fun k => wordCount k t (m + 1) true false)) := by
            intro k hk
            rw [genPoly_coeff D _ k hk, genPoly_coeff D _ k hk, wordCount_tf_succ t (m + 1) (by omega) k]
          exact polyEqMod_trans heq ih
    | false =>
      cases wl with
      | true =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
        clear hj
        induction m with
        | zero => simpa using genPoly_wordCount_false_j1 D t true
        | succ m ih =>
          have hconv := genPoly_mul_of_conv D (fun i => (incWords false t i).card)
            (fun r => wordCount r t (m + 1) false true)
            (fun k => wordCount k t (m + 2) false true)
            (fun k _ => wordCount_weakLeaders_succ false t (m + 1) (by omega) k)
          have hstep := polyEqMod_trans hconv (polyEqMod_mul (genPoly_incWords_false D t) ih)
          have hk : (1 + Polynomial.X) ^ t * fubiniKernel D t (m + 1) false true =
              fubiniKernel D t (m + 2) false true := by
            simp only [fubiniKernel, Bool.false_eq_true, ↓reduceIte]
            rw [← mul_assoc, ← pow_add]
            congr 2
            have e1 : m + 2 - 1 = m + 1 := by omega
            have e2 : m + 1 - 1 = m := by omega
            rw [e1, e2]
            ring
          rwa [hk] at hstep
      | false =>
        by_cases hj1 : j = 1
        · subst hj1; exact genPoly_wordCount_false_j1 D t false
        · have hj2 : 2 ≤ j := by omega
          intro k hk
          rw [genPoly_coeff D _ k hk, wordCount_ff_gt_one t j hj2 k]
          simp [fubiniKernel, hj1]
  have hD := hpoly D (le_refl D)
  rwa [genPoly_coeff D _ D (le_refl D)] at hD


-- Stage 6: Inclusion-Exclusion and Bijection with Valid Fubini Rankings

private noncomputable def surjWordFinset (d m j : ℕ) (wr wl : Bool) : Finset (List ℕ) := by
  classical
  exact (wordFinset d m j wr wl).filter fun w => ∀ a : Fin m, a.val + 1 ∈ w

private lemma alternating_powerset_sum {m : ℕ} (U : Finset (Fin m)) :
    (∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card)) = if U = ∅ then 1 else 0 := by
  classical
  have h1 : (∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card)) =
      ∑ k ∈ Finset.range (U.card + 1), (Nat.choose U.card k : ℤ) * (-1 : ℤ) ^ (U.card - k) := by
    have hpow : U.powerset = (Finset.range (U.card + 1)).biUnion (fun k => U.powersetCard k) := by
      ext V
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hVU
        exact ⟨V.card, by have := Finset.card_le_card hVU; omega, hVU, rfl⟩
      · rintro ⟨_, _, hVU, _⟩
        exact hVU
    rw [hpow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl (fun V hV => by rw [(Finset.mem_powersetCard.mp hV).2])]
      simp [Finset.card_powersetCard]
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro V h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
  rw [h1]
  have hbinom : (1 + (-1 : ℤ)) ^ U.card =
      ∑ k ∈ Finset.range (U.card + 1), (1 : ℤ) ^ k * (-1 : ℤ) ^ (U.card - k) * (Nat.choose U.card k : ℤ) :=
    add_pow (1 : ℤ) (-1 : ℤ) U.card
  have hsum : (∑ k ∈ Finset.range (U.card + 1), (Nat.choose U.card k : ℤ) * (-1 : ℤ) ^ (U.card - k)) =
      (1 + (-1 : ℤ)) ^ U.card := by
    rw [hbinom]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  by_cases hU : U = ∅
  · subst hU; simp
  · have hpos : U.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    simp [hU, zero_pow hpos]

private lemma surjWordFinset_card_ie (d m j : ℕ) (wr wl : Bool) :
    ((surjWordFinset d m j wr wl).card : ℤ) =
      ∑ t ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - t) * (Nat.choose m t : ℤ) * (wordCount d t j wr wl : ℤ) := by
  classical
  let imgOf : List ℕ → Finset (Fin m) := fun w =>
    Finset.univ.filter fun a : Fin m => a.val + 1 ∈ w
  let restrictTo : Finset (Fin m) → Finset (List ℕ) := fun T =>
    (wordFinset d m j wr wl).filter fun w => imgOf w ⊆ T
  -- Step 1: For each T, (restrictTo T).card = wordCount d T.card j wr wl
  have hcard_T : ∀ T : Finset (Fin m), (restrictTo T).card = wordCount d T.card j wr wl := by
    intro T
    unfold wordCount
    let emb : Fin T.card ↪o Fin m := T.orderEmbOfFin rfl
    let liftT : ℕ → ℕ := fun x =>
      if h : 1 ≤ x ∧ x ≤ T.card then (emb ⟨x - 1, by omega⟩).val + 1 else 0
    have hlift_mono : ∀ a b, a ≤ T.card → b ≤ T.card →
        (liftT a < liftT b ↔ a < b) ∧ (liftT a ≤ liftT b ↔ a ≤ b) := by
      intro a b ha hb
      have hlt : liftT a < liftT b ↔ a < b := by
        cases a with
        | zero =>
          cases b with
          | zero => simp [liftT]
          | succ b' =>
            have hb' : 1 ≤ b' + 1 ∧ b' + 1 ≤ T.card := ⟨by omega, hb⟩
            simp [liftT, hb']
        | succ a' =>
          cases b with
          | zero =>
            have ha' : 1 ≤ a' + 1 ∧ a' + 1 ≤ T.card := ⟨by omega, ha⟩
            simp [liftT, ha']
          | succ b' =>
            have ha' : 1 ≤ a' + 1 ∧ a' + 1 ≤ T.card := ⟨by omega, ha⟩
            have hb' : 1 ≤ b' + 1 ∧ b' + 1 ≤ T.card := ⟨by omega, hb⟩
            have hlt_ab : liftT (a' + 1) < liftT (b' + 1) ↔
                (emb ⟨a', by omega⟩).val + 1 < (emb ⟨b', by omega⟩).val + 1 := by
              simp [liftT, ha', hb']
            rw [hlt_ab, Nat.add_lt_add_iff_right]
            change emb ⟨a', by omega⟩ < emb ⟨b', by omega⟩ ↔ a' + 1 < b' + 1
            rw [emb.lt_iff_lt]
            simp [Fin.lt_def]
      refine ⟨hlt, ?_⟩
      constructor
      · intro hle
        by_contra hnot
        have hba : b < a := by omega
        have hlt_ba : liftT b < liftT a := by
          cases a with
          | zero => omega
          | succ a' =>
            cases b with
            | zero =>
              have ha' : 1 ≤ a' + 1 ∧ a' + 1 ≤ T.card := ⟨by omega, ha⟩
              simp [liftT, ha']
            | succ b' =>
              have ha' : 1 ≤ a' + 1 ∧ a' + 1 ≤ T.card := ⟨by omega, ha⟩
              have hb' : 1 ≤ b' + 1 ∧ b' + 1 ≤ T.card := ⟨by omega, hb⟩
              have : liftT (b' + 1) < liftT (a' + 1) ↔
                  (emb ⟨b', by omega⟩).val + 1 < (emb ⟨a', by omega⟩).val + 1 := by
                simp [liftT, ha', hb']
              rw [this, Nat.add_lt_add_iff_right]
              exact emb.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
        omega
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | hab
        · exact le_rfl
        · exact le_of_lt (hlt.mpr hab)
    have hlift_inc : ∀ (weak : Bool) (a b : ℕ), a ≤ T.card → b ≤ T.card →
        (natInc weak (liftT a) (liftT b) ↔ natInc weak a b) := by
      intro weak a b ha hb
      cases weak
      · simpa [natInc] using (hlift_mono a b ha hb).1
      · simpa [natInc] using (hlift_mono a b ha hb).2
    symm
    apply Finset.card_bij (fun w _ => w.map liftT)
    · intro w hw
      rw [mem_wordFinset] at hw
      rw [Finset.mem_filter, mem_wordFinset]
      refine ⟨⟨by simp [hw.1], fun x hx => ?_, ?_, ?_⟩, ?_⟩
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        unfold liftT
        split_ifs with h
        · have := (emb ⟨y - 1, by omega⟩).isLt; omega
        · omega
      · have hcnt : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ T.card) → (L.map liftT).count 0 = L.count 0 := by
          intro L hL
          induction L with
          | nil => simp
          | cons c cs ihc =>
            have hc := hL c (by simp)
            have ih' := ihc (fun x hx => hL x (by simp [hx]))
            cases c with
            | zero => simp [liftT, ih']
            | succ c' =>
              have hc' : 1 ≤ c' + 1 ∧ c' + 1 ≤ T.card := ⟨by omega, hc⟩
              have hne0 : liftT (c' + 1) ≠ 0 := by simp [liftT, hc']
              rw [List.map_cons, List.count_cons_of_ne (by omega : liftT (c' + 1) ≠ 0),
                List.count_cons_of_ne (by omega : c' + 1 ≠ 0), ih']
        rw [hcnt w hw.2.1, hw.2.2.1]
      · unfold listFlattened listIsRunLeader
        simp only [List.length_map, List.getElem_map]
        intro i k hi hk hik hli hlk
        have hi_le : w[i] ≤ T.card := hw.2.1 _ (List.getElem_mem hi)
        have hk_le : w[k] ≤ T.card := hw.2.1 _ (List.getElem_mem hk)
        rw [hlift_inc wl _ _ hi_le hk_le]
        refine hw.2.2.2 i k hi hk hik ?_ ?_
        · intro r hr hri
          have hr_le : w[r] ≤ T.card := hw.2.1 _ (List.getElem_mem hr)
          rw [← hlift_inc wr _ _ hr_le hi_le]
          exact hli r hr hri
        · intro r hr hrk
          have hr_le : w[r] ≤ T.card := hw.2.1 _ (List.getElem_mem hr)
          rw [← hlift_inc wr _ _ hr_le hk_le]
          exact hlk r hr hrk
      · intro a ha
        simp only [imgOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases List.mem_map.mp ha with ⟨y, hy, hyeq⟩
        dsimp only [liftT] at hyeq
        by_cases hy' : 1 ≤ y ∧ y ≤ T.card
        · rw [dif_pos hy'] at hyeq
          have hemb_eq : emb ⟨y - 1, by omega⟩ = a := Fin.ext (by omega)
          rw [← hemb_eq]
          exact Finset.orderEmbOfFin_mem T rfl _
        · rw [dif_neg hy'] at hyeq
          omega
    · intro w1 hw1 w2 hw2 heq
      rw [mem_wordFinset] at hw1 hw2
      have hlen : w1.length = w2.length := by
        have := congrArg List.length heq; simpa using this
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      have hi_eq : liftT w1[i] = liftT w2[i] := by
        have := congrArg (fun l => l[i]?) heq
        simpa [hi1, hi2] using this
      have h1 := hw1.2.1 _ (List.getElem_mem hi1)
      have h2 := hw2.2.1 _ (List.getElem_mem hi2)
      have hle1 := (hlift_mono w1[i] w2[i] h1 h2).2.mp (le_of_eq hi_eq)
      have hle2 := (hlift_mono w2[i] w1[i] h2 h1).2.mp (le_of_eq hi_eq.symm)
      omega
    · intro z hz
      rw [Finset.mem_filter, mem_wordFinset] at hz
      rcases hz with ⟨⟨hlen, hle, hcnt, hflat⟩, himg⟩
      let iso : Fin T.card ≃o T := T.orderIsoOfFin rfl
      let downT : ℕ → ℕ := fun x =>
        if h : 1 ≤ x ∧ x ≤ m then
          if hmem : ⟨x - 1, by omega⟩ ∈ T then (iso.symm ⟨⟨x - 1, by omega⟩, hmem⟩).val + 1 else 0
        else 0
      have hlift_down : ∀ x ∈ z, liftT (downT x) = x := by
        intro x hx
        cases x with
        | zero => simp [downT, liftT]
        | succ x' =>
          have hx_le : x' + 1 ≤ m := hle (x' + 1) hx
          have hxm : (⟨x', by omega⟩ : Fin m) ∈ T := by
            apply himg
            simp only [imgOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hx
          have h1 : 1 ≤ x' + 1 ∧ x' + 1 ≤ m := ⟨by omega, hx_le⟩
          have hd : downT (x' + 1) = (iso.symm ⟨⟨x', by omega⟩, hxm⟩).val + 1 := by
            simp [downT, h1, hxm]
          rw [hd]
          have hlt := (iso.symm ⟨⟨x', by omega⟩, hxm⟩).isLt
          have h2 : 1 ≤ (iso.symm ⟨⟨x', by omega⟩, hxm⟩).val + 1 ∧
              (iso.symm ⟨⟨x', by omega⟩, hxm⟩).val + 1 ≤ T.card := ⟨by omega, by omega⟩
          have hl : liftT ((iso.symm ⟨⟨x', by omega⟩, hxm⟩).val + 1) =
              (emb (iso.symm ⟨⟨x', by omega⟩, hxm⟩)).val + 1 := by
            simp [liftT, h2]
          rw [hl]
          have hemb_iso : (emb (iso.symm ⟨⟨x', by omega⟩, hxm⟩)).val = x' := by
            change ((iso (iso.symm ⟨⟨x', by omega⟩, hxm⟩)).val).val = x'
            simp
          rw [hemb_iso]
      have hmap_eq : (z.map downT).map liftT = z := by
        rw [List.map_map]
        trans z.map id
        · exact List.map_congr_left hlift_down
        · exact List.map_id z
      have hdown_le : ∀ x ∈ z.map downT, x ≤ T.card := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        unfold downT
        split_ifs with h1 h2
        · have := (iso.symm ⟨⟨y - 1, by omega⟩, h2⟩).isLt; omega
        · omega
        · omega
      refine ⟨z.map downT, ?_, hmap_eq⟩
      rw [mem_wordFinset]
      refine ⟨by simp [hlen], hdown_le, ?_, ?_⟩
      · have hcnt_eq : ((z.map downT).map liftT).count 0 = (z.map downT).count 0 := by
          have haux : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ T.card) → (L.map liftT).count 0 = L.count 0 := by
            intro L hL
            induction L with
            | nil => simp
            | cons c cs ihc =>
              have hc := hL c (by simp)
              have ih' := ihc (fun x hx => hL x (by simp [hx]))
              cases c with
              | zero => simp [liftT, ih']
              | succ c' =>
                have hc' : 1 ≤ c' + 1 ∧ c' + 1 ≤ T.card := ⟨by omega, hc⟩
                have hne0 : liftT (c' + 1) ≠ 0 := by simp [liftT, hc']
                rw [List.map_cons, List.count_cons_of_ne (by omega : liftT (c' + 1) ≠ 0),
                  List.count_cons_of_ne (by omega : c' + 1 ≠ 0), ih']
          exact haux (z.map downT) hdown_le
        rw [← hcnt_eq, hmap_eq, hcnt]
      · unfold listFlattened listIsRunLeader
        intro i k hi hk hik hli hlk
        have hi_le : (z.map downT)[i] ≤ T.card := hdown_le _ (List.getElem_mem hi)
        have hk_le : (z.map downT)[k] ≤ T.card := hdown_le _ (List.getElem_mem hk)
        rw [← hlift_inc wl _ _ hi_le hk_le]
        have hgi : liftT (z.map downT)[i] = z[i]'(by simp at hi; exact hi) := by
          have := congrArg (fun l => l[i]?) hmap_eq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem (by simp at hi; exact hi : i < z.length),
            Option.map_some, Option.some.injEq] at this
          exact this
        have hgk : liftT (z.map downT)[k] = z[k]'(by simp at hk; exact hk) := by
          have := congrArg (fun l => l[k]?) hmap_eq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem (by simp at hk; exact hk : k < z.length),
            Option.map_some, Option.some.injEq] at this
          exact this
        rw [hgi, hgk]
        refine hflat i k (by simp at hi; exact hi) (by simp at hk; exact hk) hik ?_ ?_
        · intro r hr hri
          have hr' : r < (z.map downT).length := by simp; exact hr
          have hr_le : (z.map downT)[r] ≤ T.card := hdown_le _ (List.getElem_mem hr')
          have hgr : liftT (z.map downT)[r] = z[r] := by
            have := congrArg (fun l => l[r]?) hmap_eq
            simp only [List.getElem?_map, List.getElem?_eq_getElem hr',
              List.getElem?_eq_getElem hr, Option.map_some, Option.some.injEq] at this
            exact this
          rw [← hgr, ← hgi, hlift_inc wr _ _ hr_le hi_le]
          exact hli r hr' hri
        · intro r hr hrk
          have hr' : r < (z.map downT).length := by simp; exact hr
          have hr_le : (z.map downT)[r] ≤ T.card := hdown_le _ (List.getElem_mem hr')
          have hgr : liftT (z.map downT)[r] = z[r] := by
            have := congrArg (fun l => l[r]?) hmap_eq
            simp only [List.getElem?_map, List.getElem?_eq_getElem hr',
              List.getElem?_eq_getElem hr, Option.map_some, Option.some.injEq] at this
            exact this
          rw [← hgr, ← hgk, hlift_inc wr _ _ hr_le hk_le]
          exact hlk r hr' hrk
  -- Step 2: Double sum inclusion-exclusion
  have hie : ((surjWordFinset d m j wr wl).card : ℤ) =
      ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * ((restrictTo T).card : ℤ) := by
    have hrhs : (∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * ((restrictTo T).card : ℤ)) =
        ∑ w ∈ wordFinset d m j wr wl,
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => imgOf w ⊆ T), (-1 : ℤ) ^ (m - T.card) := by
      have h1 : ∀ T : Finset (Fin m),
          (-1 : ℤ) ^ (m - T.card) * ((restrictTo T).card : ℤ) =
          ∑ w ∈ wordFinset d m j wr wl, if imgOf w ⊆ T then (-1 : ℤ) ^ (m - T.card) else 0 := by
        intro T
        have hc : ((restrictTo T).card : ℤ) =
            ∑ w ∈ wordFinset d m j wr wl, if imgOf w ⊆ T then (1 : ℤ) else 0 := by
          rw [show restrictTo T = (wordFinset d m j wr wl).filter (fun w => imgOf w ⊆ T) from rfl,
            Finset.card_filter]
          push_cast
          rfl
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_filter]
    rw [hrhs]
    have hinner : ∀ w ∈ wordFinset d m j wr wl,
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => imgOf w ⊆ T), (-1 : ℤ) ^ (m - T.card)) =
        if ∀ a : Fin m, a.val + 1 ∈ w then 1 else 0 := by
      intro w _
      let U := Finset.univ \ imgOf w
      have hbij : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => imgOf w ⊆ T),
            (-1 : ℤ) ^ (m - T.card)) =
          ∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) := by
        symm
        refine Finset.sum_bij (fun V _ => imgOf w ∪ V) ?_ ?_ ?_ ?_
        · intro V _
          simp [Finset.subset_union_left]
        · intro V1 hV1 V2 hV2 heq
          rw [Finset.mem_powerset] at hV1 hV2
          have hd1 : Disjoint (imgOf w) V1 :=
            Disjoint.mono_right hV1 disjoint_sdiff_self_right
          have hd2 : Disjoint (imgOf w) V2 :=
            Disjoint.mono_right hV2 disjoint_sdiff_self_right
          have h1 : (imgOf w ∪ V1) \ imgOf w = V1 := Finset.union_sdiff_cancel_left hd1
          have h2 : (imgOf w ∪ V2) \ imgOf w = V2 := Finset.union_sdiff_cancel_left hd2
          rw [← h1, ← h2, heq]
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          refine ⟨T \ imgOf w, ?_, Finset.union_sdiff_of_subset hT⟩
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) (Finset.Subset.refl _)
        · intro V hV
          rw [Finset.mem_powerset] at hV
          have hd : Disjoint (imgOf w) V := Disjoint.mono_right hV disjoint_sdiff_self_right
          have hc1 : (imgOf w ∪ V).card = (imgOf w).card + V.card := Finset.card_union_of_disjoint hd
          have hc2 : U.card = m - (imgOf w).card := by
            have := Finset.card_sdiff (s := imgOf w) (t := (Finset.univ : Finset (Fin m)))
            simpa [U] using this
          rw [hc1, hc2]
          congr 1
          omega
      rw [hbij, alternating_powerset_sum]
      have hiff : U = ∅ ↔ ∀ a : Fin m, a.val + 1 ∈ w := by
        simp only [U, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, Finset.mem_univ,
          true_implies, imgOf, Finset.mem_filter, true_and]
      by_cases h : ∀ a : Fin m, a.val + 1 ∈ w
      · simp [h, hiff.mpr h]
      · simp [h, show U ≠ ∅ from fun hu => h (hiff.mp hu)]
    rw [Finset.sum_congr rfl hinner]
    simp [surjWordFinset]
  -- Step 3: Group T by t = T.card
  rw [hie]
  have hgroup : (∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * ((restrictTo T).card : ℤ)) =
      ∑ t ∈ Finset.range (m + 1),
        ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
          (-1 : ℤ) ^ (m - T.card) * ((restrictTo T).card : ℤ) := by
    have huniv : (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.range (m + 1)).biUnion (fun t => (Finset.univ : Finset (Fin m)).powersetCard t) := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨T.card, by have := Finset.card_le_univ T; simp at this; omega, rfl⟩
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion]
    intro t1 _ t2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega
  rw [hgroup]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl fun T hT => by
    rw [(Finset.mem_powersetCard.mp hT).2, hcard_T T, (Finset.mem_powersetCard.mp hT).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ring

-- Bijection between valid Fubini rankings and surjWordFinset

private lemma fubiniCountWithOnes_eq_zero_of_not_range (n j : ℕ) (hn : 1 ≤ n)
    (hnot : ¬ (1 ≤ j ∧ j ≤ n)) (wr wl : Bool) :
    fubiniCountWithOnes n j wr wl = 0 := by
  classical
  unfold fubiniCountWithOnes
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ranking hr
  rw [Finset.mem_filter] at hr
  rcases hr with ⟨_, hvalid, _, hzeros⟩
  have hle : (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card ≤ n := by
    calc (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hge : 1 ≤ (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ ranking hne
    have h0 : (ranking i0).val = 0 := by
      rw [hvalid i0]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Finset.mem_filter] at hk
      exact not_lt.mpr (hmin k (Finset.mem_univ k)) hk.2
    exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, h0⟩⟩
  omega

private lemma fubiniCountWithOnes_eq_sum_surj (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (wr wl : Bool) :
    fubiniCountWithOnes n j wr wl =
      ∑ m ∈ Finset.range (n - j + 1), (surjWordFinset (n - j) m j wr wl).card := by
  classical
  let d := n - j
  have hdj : d + j = n := by omega
  unfold fubiniCountWithOnes
  let validRankings := (Finset.univ : Finset (Fin n → Fin n)).filter fun ranking =>
    fubiniRankIsValid ranking ∧ fubiniIsFlattened wr wl ranking ∧
      (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card = j
  -- Map each (m, w) with w ∈ surjWordFinset d m j wr wl to a valid Fubini ranking
  let mkRank : List ℕ → (Fin n → Fin n) := fun w i =>
    ⟨(Finset.univ.filter fun k : Fin n => w[k.val]?.getD 0 < w[i.val]?.getD 0).card, by
      have hlt : (Finset.univ.filter fun k : Fin n => w[k.val]?.getD 0 < w[i.val]?.getD 0) ⊂
          (Finset.univ : Finset (Fin n)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h => ?_⟩
        have hi : i ∈ Finset.univ.filter fun k : Fin n => w[k.val]?.getD 0 < w[i.val]?.getD 0 := by
          rw [h]; exact Finset.mem_univ i
        rw [Finset.mem_filter] at hi
        exact lt_irrefl _ hi.2
      calc (Finset.univ.filter fun k : Fin n => w[k.val]?.getD 0 < w[i.val]?.getD 0).card
          < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hlt
        _ = n := by simp⟩
  have hmk_order : ∀ (w : List ℕ) (k i : Fin n),
      (mkRank w k < mkRank w i ↔ w[k.val]?.getD 0 < w[i.val]?.getD 0) ∧
      (mkRank w k ≤ mkRank w i ↔ w[k.val]?.getD 0 ≤ w[i.val]?.getD 0) := by
    intro w k i
    have hlt : mkRank w k < mkRank w i ↔ w[k.val]?.getD 0 < w[i.val]?.getD 0 := by
      simp only [Fin.lt_def, mkRank]
      constructor
      · intro hc
        by_contra hnot
        have hsub : (Finset.univ.filter fun r : Fin n => w[r.val]?.getD 0 < w[i.val]?.getD 0) ⊆
            (Finset.univ.filter fun r : Fin n => w[r.val]?.getD 0 < w[k.val]?.getD 0) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ r, by omega⟩
        have := Finset.card_le_card hsub
        omega
      · intro hki
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ r, by omega⟩
        · have hk_in : k ∈ Finset.univ.filter fun r : Fin n => w[r.val]?.getD 0 < w[i.val]?.getD 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩
          rw [← heq, Finset.mem_filter] at hk_in
          exact lt_irrefl _ hk_in.2
    refine ⟨hlt, ?_⟩
    constructor
    · intro hle
      by_contra hnot
      have hlt_ik : mkRank w i < mkRank w k := by
        simp only [Fin.lt_def, mkRank]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ r, by omega⟩
        · have hi_in : i ∈ Finset.univ.filter fun r : Fin n => w[r.val]?.getD 0 < w[k.val]?.getD 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          rw [← heq, Finset.mem_filter] at hi_in
          exact lt_irrefl _ hi_in.2
      exact not_lt.mpr hle hlt_ik
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact le_of_eq (Fin.ext (by simp [mkRank, heq]))
      · exact le_of_lt (hlt.mpr hlt')
  have hmk_inc : ∀ (weak : Bool) (w : List ℕ) (k i : Fin n),
      fubiniIncreases weak (mkRank w k) (mkRank w i) ↔
      natInc weak (w[k.val]?.getD 0) (w[i.val]?.getD 0) := by
    intro weak w k i
    cases weak
    · simpa [fubiniIncreases, natInc] using (hmk_order w k i).1
    · simpa [fubiniIncreases, natInc] using (hmk_order w k i).2
  have hbi : validRankings.card =
      ((Finset.range (d + 1)).biUnion fun m =>
        (surjWordFinset d m j wr wl).image mkRank).card := by
    congr 1
    ext ranking
    rw [Finset.mem_biUnion]
    constructor
    · intro hr
      rw [Finset.mem_filter] at hr
      rcases hr with ⟨_, hvalid, hflat, hzeros⟩
      let img : Finset (Fin n) := Finset.univ.image ranking
      have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ img := by
        have hpos : 0 < (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card := by omega
        rcases Finset.card_pos.mp hpos with ⟨i0, hi0⟩
        rw [Finset.mem_filter] at hi0
        exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, Fin.ext hi0.2⟩
      have himg_pos : 1 ≤ img.card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, h0_mem⟩
      let m := img.card - 1
      have hm_le : m ≤ d := by
        have herase : (img.erase ⟨0, by omega⟩).card = m := Finset.card_erase_of_mem h0_mem
        have hsub : img.erase ⟨0, by omega⟩ ⊆
            (Finset.univ.filter fun i : Fin n => (ranking i).val ≠ 0).image ranking := by
          intro v hv
          rw [Finset.mem_erase] at hv
          rcases Finset.mem_image.mp hv.2 with ⟨i, _, rfl⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 =>
            hv.1 (Fin.ext h0)⟩, rfl⟩
        have hle1 : m ≤ (Finset.univ.filter fun i : Fin n => (ranking i).val ≠ 0).card := by
          rw [← herase]
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hcompl : (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card +
            (Finset.univ.filter fun i : Fin n => (ranking i).val ≠ 0).card = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (fun i => (ranking i).val = 0)
        omega
      let iso : Fin (m + 1) ≃o img := img.orderIsoOfFin (by omega)
      have hiso0 : (iso ⟨0, by omega⟩).val = ⟨0, by omega⟩ := by
        have hle0 : (⟨0, by omega⟩ : Fin n) ≤ (iso ⟨0, by omega⟩).val := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hge0 : (iso ⟨0, by omega⟩).val ≤ ⟨0, by omega⟩ := by
          have h1 : (⟨0, by omega⟩ : Fin (m + 1)) ≤ iso.symm ⟨⟨0, by omega⟩, h0_mem⟩ :=
            Fin.mk_le_mk.mpr (Nat.zero_le _)
          have h2 : iso ⟨0, by omega⟩ ≤ iso (iso.symm ⟨⟨0, by omega⟩, h0_mem⟩) := iso.monotone h1
          rw [OrderIso.apply_symm_apply] at h2
          exact h2
        exact le_antisymm hge0 hle0
      let w : List ℕ := List.ofFn fun i : Fin n =>
        (iso.symm ⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).val
      have hw_get : ∀ i : Fin n, w[i.val]?.getD 0 =
          (iso.symm ⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).val := by
        intro i
        simp [w]
      have hw_order : ∀ k i : Fin n,
          (w[k.val]?.getD 0 < w[i.val]?.getD 0 ↔ ranking k < ranking i) ∧
          (w[k.val]?.getD 0 ≤ w[i.val]?.getD 0 ↔ ranking k ≤ ranking i) := by
        intro k i
        rw [hw_get k, hw_get i]
        constructor
        · change iso.symm ⟨ranking k, _⟩ < iso.symm ⟨ranking i, _⟩ ↔ ranking k < ranking i
          rw [iso.symm.lt_iff_lt]
          rfl
        · change iso.symm ⟨ranking k, _⟩ ≤ iso.symm ⟨ranking i, _⟩ ↔ ranking k ≤ ranking i
          rw [iso.symm.le_iff_le]
          rfl
      have hw_zero : ∀ i : Fin n, w[i.val]?.getD 0 = 0 ↔ (ranking i).val = 0 := by
        intro i
        rw [hw_get i]
        constructor
        · intro h0
          have hfin : iso.symm ⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = ⟨0, by omega⟩ :=
            Fin.ext h0
          have := congrArg (fun x => (iso x).val) hfin
          simp only [OrderIso.apply_symm_apply, hiso0] at this
          exact congrArg Fin.val this
        · intro h0
          have hfin : (⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : img) = iso ⟨0, by omega⟩ :=
            Subtype.ext (by rw [hiso0]; exact Fin.ext h0)
          rw [hfin, OrderIso.symm_apply_apply]
      refine ⟨m, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩
      · rw [surjWordFinset, Finset.mem_filter, mem_wordFinset]
        refine ⟨⟨by simp [w, hdj], fun x hx => ?_, ?_, ?_⟩, ?_⟩
        · simp only [w, List.mem_ofFn] at hx
          rcases hx with ⟨i, rfl⟩
          omega
        · rw [List.count_eq_length_filter]
          have hcard_eq : (w.filter (· == 0)).length =
              (Finset.univ.filter fun i : Fin n => (ranking i).val = 0).card := by
            have h1 : (w.filter (· == 0)).length =
                ((List.finRange n).filter fun i : Fin n => decide ((ranking i).val = 0)).length := by
              have hw_eq : w = (List.finRange n).map (fun i : Fin n => w[i.val]?.getD 0) := by
                refine List.ext_getElem (by simp [w]) fun i hi1 hi2 => by simp [w]
              conv_lhs => rw [hw_eq, List.filter_map, List.length_map]
              refine congrArg List.length (List.filter_congr fun i _ => ?_)
              simp only [Function.comp_def]
              by_cases h0 : (ranking i).val = 0
              · simp [h0, (hw_zero i).mpr h0]
              · have hne : w[i.val]?.getD 0 ≠ 0 := fun h => h0 ((hw_zero i).mp h)
                simp [h0, hne]
            rw [h1]
            have h2 : (Finset.univ.filter fun i : Fin n => (ranking i).val = 0) =
                ((List.finRange n).filter fun i : Fin n => decide ((ranking i).val = 0)).toFinset := by
              ext i; simp
            rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
          rw [hcard_eq, hzeros]
        · unfold listFlattened listIsRunLeader
          intro i k hi hk hik hli hlk
          have hin : i < n := by simp [w] at hi; exact hi
          have hkn : k < n := by simp [w] at hk; exact hk
          have hget_eq : ∀ (r : ℕ) (hr : r < w.length) (hrn : r < n),
              w[r] = w[r]?.getD 0 := fun r hr _ => by simp [hr]
          rw [hget_eq i hi hin, hget_eq k hk hkn]
          have hinc_wl : natInc wl (w[i]?.getD 0) (w[k]?.getD 0) ↔
              fubiniIncreases wl (ranking ⟨i, hin⟩) (ranking ⟨k, hkn⟩) := by
            cases wl
            · simpa [natInc, fubiniIncreases] using (hw_order ⟨i, hin⟩ ⟨k, hkn⟩).1
            · simpa [natInc, fubiniIncreases] using (hw_order ⟨i, hin⟩ ⟨k, hkn⟩).2
          rw [hinc_wl]
          refine hflat ⟨i, hin⟩ ⟨k, hkn⟩ hik ?_ ?_
          · intro r hr
            have hrw : r.val < w.length := by simp [w]
            have hinc_wr : fubiniIncreases wr (ranking r) (ranking ⟨i, hin⟩) ↔
                natInc wr w[r.val] w[i] := by
              rw [hget_eq r.val hrw r.isLt, hget_eq i hi hin]
              cases wr
              · simpa [natInc, fubiniIncreases] using (hw_order r ⟨i, hin⟩).1.symm
              · simpa [natInc, fubiniIncreases] using (hw_order r ⟨i, hin⟩).2.symm
            rw [hinc_wr]
            exact hli r.val hrw hr
          · intro r hr
            have hrw : r.val < w.length := by simp [w]
            have hinc_wr : fubiniIncreases wr (ranking r) (ranking ⟨k, hkn⟩) ↔
                natInc wr w[r.val] w[k] := by
              rw [hget_eq r.val hrw r.isLt, hget_eq k hk hkn]
              cases wr
              · simpa [natInc, fubiniIncreases] using (hw_order r ⟨k, hkn⟩).1.symm
              · simpa [natInc, fubiniIncreases] using (hw_order r ⟨k, hkn⟩).2.symm
            rw [hinc_wr]
            exact hlk r.val hrw hr
        · intro a
          have hmem_img : (iso ⟨a.val + 1, by omega⟩).val ∈ img := (iso ⟨a.val + 1, by omega⟩).property
          rcases Finset.mem_image.mp hmem_img with ⟨i, _, hi⟩
          simp only [w, List.mem_ofFn]
          refine ⟨i, ?_⟩
          have : (⟨ranking i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : img) =
              iso ⟨a.val + 1, by omega⟩ := Subtype.ext hi
          rw [this, OrderIso.symm_apply_apply]
      · ext i
        simp only [mkRank]
        rw [hvalid i]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hw_order k i).1
    · rintro ⟨m, hm, hr⟩
      rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
      rw [surjWordFinset, Finset.mem_filter, mem_wordFinset] at hw
      rcases hw with ⟨⟨hlen, hle, hcnt, hflat⟩, hsurj⟩
      have hlen_n : w.length = n := by omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · -- fubiniRankIsValid (mkRank w)
        intro i
        simp only [mkRank]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmk_order w k i).1.symm
      · -- fubiniIsFlattened wr wl (mkRank w)
        intro i k hik hli hlk
        rw [hmk_inc wl w i k]
        have hi : i.val < w.length := by omega
        have hk : k.val < w.length := by omega
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, Option.getD_some]
        refine hflat i.val k.val hi hk hik ?_ ?_
        · intro r hr hri
          have hrn : r < n := by omega
          have h := hli ⟨r, hrn⟩ hri
          rw [hmk_inc wr w ⟨r, hrn⟩ i] at h
          simpa [hr, hi] using h
        · intro r hr hrk
          have hrn : r < n := by omega
          have h := hlk ⟨r, hrn⟩ hrk
          rw [hmk_inc wr w ⟨r, hrn⟩ k] at h
          simpa [hr, hk] using h
      · -- count of zeros = j
        have hzero_iff : ∀ i : Fin n, (mkRank w i).val = 0 ↔ w[i.val]?.getD 0 = 0 := by
          intro i
          simp only [mkRank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
            Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          constructor
          · intro hall
            have h0in : 0 ∈ w := List.count_pos_iff.mp (by omega)
            obtain ⟨r, hr, hr0⟩ := List.mem_iff_getElem.mp h0in
            have hrn : r < n := by omega
            have := hall ⟨r, hrn⟩
            simp [hr, hr0] at this
            omega
          · intro h0 k
            omega
        have hcard_eq : (Finset.univ.filter fun i : Fin n => (mkRank w i).val = 0).card = w.count 0 := by
          rw [List.count_eq_length_filter]
          have h1 : (w.filter (· == 0)).length =
              ((List.finRange n).filter fun i : Fin n => decide ((mkRank w i).val = 0)).length := by
            have hw_eq : w = (List.finRange n).map (fun i : Fin n => w[i.val]?.getD 0) := by
              refine List.ext_getElem (by simp [hlen_n]) fun i hi1 hi2 => by simp [hi1]
            conv_lhs => rw [hw_eq, List.filter_map, List.length_map]
            refine congrArg List.length (List.filter_congr fun i _ => ?_)
            simp only [Function.comp_def]
            by_cases h0 : (mkRank w i).val = 0
            · simp [h0, (hzero_iff i).mp h0]
            · have hne : w[i.val]?.getD 0 ≠ 0 := fun h => h0 ((hzero_iff i).mpr h)
              simp [h0, hne]
          rw [h1]
          have h2 : (Finset.univ.filter fun i : Fin n => (mkRank w i).val = 0) =
              ((List.finRange n).filter fun i : Fin n => decide ((mkRank w i).val = 0)).toFinset := by
            ext i; simp
          rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        rw [hcard_eq, hcnt]
  -- Helper: distinct values of mkRank w equals m + 1, and w is uniquely recovered from mkRank w!
  have hrecover : ∀ (m1 m2 : ℕ) (w1 w2 : List ℕ),
      w1 ∈ surjWordFinset d m1 j wr wl → w2 ∈ surjWordFinset d m2 j wr wl →
      mkRank w1 = mkRank w2 → m1 = m2 ∧ w1 = w2 := by
    intro m1 m2 w1 w2 hw1 hw2 heq
    rw [surjWordFinset, Finset.mem_filter, mem_wordFinset] at hw1 hw2
    have hl1 : w1.length = n := by omega
    have hl2 : w2.length = n := by omega
    -- For any surj word w on {0..m}, w[i] = the count of distinct values in w strictly < w[i] = (img.filter (< mkRank w i)).card!
    have hval_eq : ∀ (m : ℕ) (w : List ℕ),
        w.length = n → (∀ x ∈ w, x ≤ m) → w.count 0 = j → (∀ a : Fin m, a.val + 1 ∈ w) →
        ∀ i : Fin n, w[i.val]?.getD 0 =
          ((Finset.univ.image (mkRank w)).filter fun v => v < mkRank w i).card := by
      intro m w hwl hwle hwcnt hwsurj i
      have hi : i.val < w.length := by omega
      simp only [List.getElem?_eq_getElem hi, Option.getD_some]
      -- Bijection between Finset.range w[i] and (img.filter (< mkRank w i))
      have hcard : ((Finset.univ.image (mkRank w)).filter fun v => v < mkRank w i).card =
          (Finset.range w[i.val]).card := by
        symm
        refine Finset.card_bij (fun r hr =>
          mkRank w ⟨(w.idxOf r), by
            have hrm : r ∈ w := by
              rw [Finset.mem_range] at hr
              have hwi : w[i.val] ≤ m := hwle _ (List.getElem_mem hi)
              cases r with
              | zero => exact List.count_pos_iff.mp (by omega)
              | succ r' => exact hwsurj ⟨r', by omega⟩
            have := List.idxOf_lt_length_of_mem hrm; omega⟩) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [(hmk_order w _ i).1]
          have hrm : r ∈ w := by
            rw [Finset.mem_range] at hr
            have hwi : w[i.val] ≤ m := hwle _ (List.getElem_mem hi)
            cases r with
            | zero => exact List.count_pos_iff.mp (by omega)
            | succ r' => exact hwsurj ⟨r', by omega⟩
          have hlt := List.idxOf_lt_length_of_mem hrm
          simp only [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hi, Option.getD_some,
            List.getElem_idxOf hlt]
          exact Finset.mem_range.mp hr
        · intro r1 hr1 r2 hr2 hmk_eq
          have hget : ∀ r, r ∈ Finset.range w[i.val] → r ∈ w := fun r hr => by
            rw [Finset.mem_range] at hr
            have hwi : w[i.val] ≤ m := hwle _ (List.getElem_mem hi)
            cases r with
            | zero => exact List.count_pos_iff.mp (by omega)
            | succ r' => exact hwsurj ⟨r', by omega⟩
          have hm1 := hget r1 hr1
          have hm2 := hget r2 hr2
          have hlt1 := List.idxOf_lt_length_of_mem hm1
          have hlt2 := List.idxOf_lt_length_of_mem hm2
          have hle1 := (hmk_order w ⟨w.idxOf r1, by omega⟩ ⟨w.idxOf r2, by omega⟩).2.mp (le_of_eq hmk_eq)
          have hle2 := (hmk_order w ⟨w.idxOf r2, by omega⟩ ⟨w.idxOf r1, by omega⟩).2.mp (le_of_eq hmk_eq.symm)
          simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some,
            List.getElem_idxOf hlt1, List.getElem_idxOf hlt2] at hle1 hle2
          omega
        · intro v hv
          rw [Finset.mem_filter] at hv
          rcases Finset.mem_image.mp hv.1 with ⟨k, _, rfl⟩
          have hklt := (hmk_order w k i).1.mp hv.2
          have hk : k.val < w.length := by omega
          simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some] at hklt
          refine ⟨w[k.val], Finset.mem_range.mpr hklt, ?_⟩
          have hlt_idx := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
          have hle1 := (hmk_order w ⟨w.idxOf w[k.val], by omega⟩ k).2.mpr (by
            simp [List.getElem?_eq_getElem hlt_idx, List.getElem?_eq_getElem hk, List.getElem_idxOf hlt_idx])
          have hle2 := (hmk_order w k ⟨w.idxOf w[k.val], by omega⟩).2.mpr (by
            simp [List.getElem?_eq_getElem hlt_idx, List.getElem?_eq_getElem hk, List.getElem_idxOf hlt_idx])
          exact le_antisymm hle1 hle2
      rw [hcard, Finset.card_range]
    have hw_eq : w1 = w2 := by
      refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
      have hv1 := hval_eq m1 w1 hl1 hw1.1.2.1 hw1.1.2.2.1 hw1.2 ⟨i, by omega⟩
      have hv2 := hval_eq m2 w2 hl2 hw2.1.2.1 hw2.1.2.2.1 hw2.2 ⟨i, by omega⟩
      rw [heq] at hv1
      have hsame : w1[i]?.getD 0 = w2[i]?.getD 0 := hv1.trans hv2.symm
      simpa [hi1, hi2] using hsame
    refine ⟨?_, hw_eq⟩
    subst hw_eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm2 : m2 ∈ w1 := by
        cases m2 with
        | zero => omega
        | succ m2' => exact hw2.2 ⟨m2', by omega⟩
      have := hw1.1.2.1 m2 hm2
      omega
    · have hm1 : m1 ∈ w1 := by
        cases m1 with
        | zero => omega
        | succ m1' => exact hw1.2 ⟨m1', by omega⟩
      have := hw2.1.2.1 m1 hm1
      omega
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    apply Finset.card_image_of_injOn
    intro w1 hw1 w2 hw2 heq
    exact (hrecover m m w1 w2 hw1 hw2 heq).2
  · intro m1 _ m2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_image.mp hr1 with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp hr2 with ⟨w2, hw2, heq⟩
    exact hne (hrecover m1 m2 w1 w2 hw1 hw2 heq.symm).1

theorem wishpool_solution : wishpool_target_prop := by
  intro n j hn wr wl
  unfold fubiniCountFormula
  by_cases hrange : 1 ≤ j ∧ j ≤ n
  · simp only [hrange, ↓reduceIte]
    rw [fubiniCountWithOnes_eq_sum_surj n j hrange.1 hrange.2 wr wl]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [surjWordFinset_card_ie (n - j) m j wr wl]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [wordCount_eq_kernel_coeff (n - j) t j hrange.1 wr wl]
  · simp only [hrange, ↓reduceIte]
    rw [fubiniCountWithOnes_eq_zero_of_not_range n j hn hrange wr wl]
    rfl
