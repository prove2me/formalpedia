-- Prove2me | solution 1 for QCEquivAnd.example_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:22:47.026876+00:00
-- url     : https://prove2.me/submissions/aba09c92-f0f3-4c7b-b896-eb972292f45c

import Mathlib
import Definitions.hex_f0.hex_85.Def_QCEquivAnd_Gates

open QCEquivAnd Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma qce_sign {S T : Finset ι} (h : T ⊆ S) :
    (-1 : ℝ) ^ (S.card - T.card) = (-1) ^ S.card * (-1) ^ T.card := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card h)
  rw [hc, Nat.add_sub_cancel_left, pow_add]
  have : ((-1 : ℝ) ^ T.card) * (-1) ^ T.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-(-1 : ℝ) ^ c) * this

omit [Fintype ι] in
lemma qce_alt (X : Finset ι) : ∑ U ∈ X.powerset, (-1 : ℝ) ^ U.card = if X = ∅ then 1 else 0 := by
  have := Finset.sum_powerset_neg_one_pow_card (x := X)
  exact_mod_cast this

omit [Fintype ι] in
/-- The sum over the interval `[T, X]` of `(-1)^|S|`. -/
lemma qce_interval (T X : Finset ι) (hT : T ⊆ X) :
    ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ S.card =
      (-1) ^ T.card * if X \ T = ∅ then 1 else 0 := by
  have himg : X.powerset.filter (fun S => T ⊆ S) = (X \ T).powerset.image (fun U => T ∪ U) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hSX, hTS⟩
      refine ⟨S \ T, sdiff_subset_sdiff hSX le_rfl, ?_⟩
      exact union_sdiff_of_subset hTS
    · rintro ⟨U, hU, rfl⟩
      exact ⟨union_subset hT (hU.trans sdiff_subset), subset_union_left⟩
  rw [himg, sum_image, ← qce_alt, mul_sum]
  · refine sum_congr rfl fun U hU => ?_
    rw [mem_powerset] at hU
    rw [card_union_of_disjoint (disjoint_of_subset_right hU disjoint_sdiff), pow_add]
  · intro U hU V hV hUV
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hU hV
    have hU' : Disjoint T U := disjoint_of_subset_right hU disjoint_sdiff
    have hV' : Disjoint T V := disjoint_of_subset_right hV disjoint_sdiff
    have h1 := congrArg (· \ T) hUV
    simp only at h1
    rwa [union_sdiff_cancel_left hU', union_sdiff_cancel_left hV'] at h1

lemma qce_prod_bit (S : Finset ι) (x : Cube ι) :
    ∏ i ∈ S, bit (x i) = if S ⊆ univ.filter (fun i => x i = true) then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => by
      have := h hi; simp only [mem_filter, mem_univ, true_and] at this; simp [bit, this]
  · rw [not_subset] at h
    obtain ⟨i, hi, hx⟩ := h
    exact prod_eq_zero hi (by simp only [mem_filter, mem_univ, true_and] at hx; simp [bit, hx])

lemma qce_indicator (x : Cube ι) : indicator (univ.filter fun i => x i = true) = x := by
  funext i; simp [indicator]

/-- Möbius inversion: the multilinear representation evaluates back to the function. -/
lemma qce_eval_toPoly (h : Cube ι → ℝ) (x : Cube ι) : (toPoly h).eval x = h x := by
  set X := univ.filter fun i => x i = true with hX
  have h1 : (toPoly h).eval x = ∑ S ∈ X.powerset, toPoly h S := by
    simp only [MLPoly.eval, qce_prod_bit, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext S; simp [hX]
  rw [h1]
  simp only [toPoly]
  have h2 : ∀ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * h (indicator T) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ S.card * ((-1) ^ T.card * h (indicator T)) := by
    intro S _
    refine sum_congr rfl fun T hT => ?_
    rw [qce_sign (mem_powerset.1 hT)]; ring
  rw [sum_congr rfl h2]
  rw [sum_comm' (t' := X.powerset) (s' := fun T => X.powerset.filter fun S => T ⊆ S)]
  · have h3 : ∀ T ∈ X.powerset, ∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
        (-1 : ℝ) ^ S.card * ((-1) ^ T.card * h (indicator T)) =
        if T = X then h (indicator T) else 0 := by
      intro T hT
      rw [← sum_mul, qce_interval T X (mem_powerset.1 hT)]
      have hsq : ((-1 : ℝ) ^ T.card) * (-1) ^ T.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      by_cases hTX : T = X
      · rw [hTX] at hsq ⊢
        rw [if_pos rfl, sdiff_self, bot_eq_empty, if_pos rfl, mul_one]
        linear_combination h (indicator X) * hsq
      · have : X \ T ≠ ∅ := by
          intro he
          exact hTX (Subset.antisymm (mem_powerset.1 hT) (sdiff_eq_empty_iff_subset.1 he))
        simp [this, hTX]
    rw [sum_congr rfl h3, sum_ite_eq' X.powerset X, if_pos (mem_powerset.2 le_rfl), hX,
      qce_indicator]
  · intro S T
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hS, hT⟩; exact ⟨⟨hS, hT⟩, hT.trans hS⟩
    · rintro ⟨⟨hS, hT⟩, _⟩; exact ⟨hS, hT⟩

/-- `Or` over the variables in `A`, as a real function. -/
def qceG (A : Finset ι) : Cube ι → ℝ := fun x => bit (decide (∃ i ∈ A, x i = true))

omit [Fintype ι] in
lemma qce_coeff (A S : Finset ι) :
    toPoly (qceG A) S = (-1) ^ S.card * ((if S = ∅ then 1 else 0) - if S \ A = ∅ then 1 else 0) := by
  simp only [toPoly]
  have h1 : ∀ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * qceG A (indicator T) =
      (-1) ^ S.card * ((-1) ^ T.card - if Disjoint T A then (-1) ^ T.card else 0) := by
    intro T hT
    rw [qce_sign (mem_powerset.1 hT)]
    by_cases hd : Disjoint T A
    · have : ¬ ∃ i ∈ A, indicator T i = true := by
        rintro ⟨i, hiA, hiT⟩
        simp only [indicator, decide_eq_true_eq] at hiT
        exact disjoint_left.1 hd hiT hiA
      simp [qceG, bit, this, hd]
    · have : ∃ i ∈ A, indicator T i = true := by
        rw [not_disjoint_iff] at hd
        obtain ⟨i, hiT, hiA⟩ := hd
        exact ⟨i, hiA, by simp [indicator, hiT]⟩
      simp [qceG, bit, this, hd]
  rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib, ← sum_filter, qce_alt]
  have h2 : S.powerset.filter (fun T => Disjoint T A) = (S \ A).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_sdiff]
  rw [h2, qce_alt]

omit [Fintype ι] in
lemma qce_support (A S : Finset ι) : toPoly (qceG A) S ≠ 0 ↔ S ≠ ∅ ∧ S ⊆ A := by
  rw [qce_coeff]
  by_cases h0 : S = ∅
  · subst h0; simp
  · by_cases hA : S ⊆ A
    · have : S \ A = ∅ := sdiff_eq_empty_iff_subset.2 hA
      simp [h0, hA, this]
    · have : S \ A ≠ ∅ := fun h => hA (sdiff_eq_empty_iff_subset.1 h)
      simp [h0, hA, this]

lemma qce_deg (A : Finset ι) : (toPoly (qceG A)).deg = A.card := by
  unfold MLPoly.deg MLPoly.support
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    rw [mem_filter] at hS
    exact card_le_card ((qce_support A S).1 hS.2).2
  · by_cases hA : A = ∅
    · subst hA; simp
    · exact Finset.le_sup (f := fun S : Finset ι => S.card)
        (mem_filter.2 ⟨mem_univ _, (qce_support A A).2 ⟨hA, le_rfl⟩⟩)

lemma qce_orFn (n : ℕ) : boolFn (orFn n) = qceG (univ : Finset (Fin n)) := by
  funext x; simp [boolFn, orFn, qceG]

lemma qce_orTree_mem {n : ℕ} (ρ : Restriction (Fin n)) : ρ ∈ orTree n ↔ ρ = starAssign ρ.free := by
  simp only [orTree, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    funext i
    simp only [starAssign, Restriction.free, mem_filter, mem_univ, true_and]
    split_ifs with hi
    · exact hi
    · have := h i
      cases hρ : ρ i with
      | none => exact absurd hρ hi
      | some b => cases b <;> simp_all
  · intro h i
    rw [h]
    simp only [starAssign]
    split_ifs <;> simp

lemma qce_starAssign_mem {n : ℕ} (A : Finset (Fin n)) : starAssign A ∈ orTree n := by
  simp only [orTree, mem_filter, mem_univ, true_and, starAssign]
  intro i; split_ifs <;> simp

lemma qce_restrict {n : ℕ} (ρ : Restriction (Fin n)) (hρ : ρ ∈ orTree n) :
    restrictFn ρ (toPoly (boolFn (orFn n))).eval = qceG ρ.free := by
  have h0 : ∀ i, ρ i ≠ some true := by
    simpa only [orTree, mem_filter, mem_univ, true_and] using hρ
  funext x
  simp only [restrictFn, qce_eval_toPoly, qce_orFn, qceG]
  congr 2
  apply propext
  constructor
  · rintro ⟨i, -, hi⟩
    simp only [Restriction.fill] at hi
    cases hρi : ρ i with
    | none =>
      exact ⟨i, by simp [Restriction.free, hρi], by simpa [hρi] using hi⟩
    | some b =>
      cases b with
      | false => simp [hρi] at hi
      | true => exact absurd hρi (h0 i)
  · rintro ⟨i, hi, hx⟩
    refine ⟨i, mem_univ _, ?_⟩
    simp only [Restriction.free, mem_filter, mem_univ, true_and] at hi
    simp [Restriction.fill, hi, hx]

theorem solution (n : ℕ) :
    spar (orFn n) = 2 ^ n - 1 ∧ IsSemiAdaptiveTree n (orTree n) ∧ coreVars (orTree n) = Finset.univ ∧
      IsMaxDegTree (toPoly (boolFn (orFn n))) (orTree n) := by
  have himg : orTree n = (univ : Finset (Finset (Fin n))).image starAssign := by
    ext ρ
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro h; exact ⟨ρ.free, ((qce_orTree_mem ρ).1 h).symm⟩
    · rintro ⟨A, rfl⟩; exact qce_starAssign_mem A
  have hinj : Function.Injective (starAssign (ι := Fin n)) := by
    intro A B h
    ext i
    have := congrFun h i
    simp only [starAssign] at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spar MLPoly.spar MLPoly.support
    rw [qce_orFn]
    have : (univ : Finset (Finset (Fin n))).filter (fun S => toPoly (qceG univ) S ≠ 0) =
        univ.erase ∅ := by
      ext S
      simp [qce_support]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
  · refine ⟨?_, univ, by simp, fun ρ _ i hi => absurd (mem_univ i) hi, fun A _ => ?_⟩
    · rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_finset, Fintype.card_fin]
    · refine ⟨starAssign A, ⟨qce_starAssign_mem A, fun i _ => rfl⟩, ?_⟩
      rintro ρ ⟨-, hρ⟩
      funext i
      exact hρ i (mem_univ i)
  · ext i
    simp only [coreVars, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨starAssign univ, qce_starAssign_mem _, by simp [starAssign]⟩
  · intro ρ hρ
    unfold IsMaxDegree MLPoly.restrict
    rw [qce_restrict ρ hρ, qce_deg]
