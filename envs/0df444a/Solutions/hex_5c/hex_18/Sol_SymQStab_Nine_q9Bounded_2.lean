-- Prove2me | solution 2 for SymQStab.Nine.q9Bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:37:08.11311+00:00
-- url     : https://prove2.me/submissions/fbcf45a4-7ffb-4a7e-84de-b83f93b4ecd8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_13.hex_ab.Thm_SymQStab_Nine_endpointBoundaries
import Theorems.hex_ea.hex_3a.Thm_SymQStab_Nine_monotoneStrict
import Theorems.hex_da.hex_75.Thm_SymQStab_Nine_booleanToBounded
import Theorems.hex_df.hex_c8.Thm_SymQStab_Nine_monotoneRearrangementQ9

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma F9_neg (t : ℝ) : F9 (-t) = F9 t := by
  unfold F9; ring

private lemma expect_F9_noiseOp_neg {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => F9 (noiseOp (-ρ) f x)) = expect (fun x => F9 (noiseOp ρ f x)) := by
  have hker : ∀ x y : Fin N → Bool, noiseKernel (-ρ) x y = noiseKernel ρ (fun i => !x i) y := by
    intro x y
    unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring
  have hop : ∀ x : Fin N → Bool, noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
    intro x
    unfold noiseOp
    refine Finset.sum_congr rfl fun y _ => by rw [hker]
  unfold expect
  congr 1
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  calc ∑ x, F9 (noiseOp (-ρ) f x)
      = ∑ x, F9 (noiseOp ρ f (e x)) := Finset.sum_congr rfl fun x _ => by rw [hop x]; rfl
    _ = ∑ x, F9 (noiseOp ρ f x) := Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (s : ℝ) (x : Fin N → Bool) :
    (∑ y : Fin N → Bool, noiseKernel ρ x y * (if y i then s else -s)) =
      if x i then ρ * s else -(ρ * s) := by
  let k : Fin N → Bool → ℝ := fun j b =>
    if j = i then (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if b then s else -s)
    else (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  have hprod : ∀ y : Fin N → Bool,
      noiseKernel ρ x y * (if y i then s else -s) = ∏ j : Fin N, k j (y j) := by
    intro y
    unfold noiseKernel
    rw [← Finset.prod_mul_prod_compl {i}]
    have h1 : ∏ j ∈ ({i} : Finset (Fin N)), (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) =
        if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2 := Finset.prod_singleton _ i
    rw [h1, mul_assoc, mul_comm _ (if y i then s else -s), ← mul_assoc]
    have h_lhs_i : (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then s else -s) =
        ∏ j ∈ ({i} : Finset (Fin N)), k j (y j) := by
      rw [Finset.prod_singleton]; simp [k]
    rw [← Finset.prod_mul_prod_compl {i}, h_lhs_i]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    simp [k, hji]
  simp_rw [hprod]
  rw [← Fintype.prod_sum k]
  have hfactor : ∀ j : Fin N, j ≠ i → (∑ b : Bool, k j b) = 1 := by
    intro j hj
    rw [Fintype.sum_bool]
    simp only [k, hj, ↓reduceIte]
    cases x j <;> simp <;> ring
  rw [← Finset.prod_mul_prod_compl {i}, Finset.prod_singleton]
  have hcompl : ∏ j ∈ ({i} : Finset (Fin N))ᶜ, (∑ b : Bool, k j b) = 1 :=
    Finset.prod_eq_one fun j hj => hfactor j (by simpa using hj)
  rw [hcompl, mul_one, Fintype.sum_bool]
  simp only [k, ↓reduceIte]
  cases x i <;> simp <;> ring

private lemma expect_F9_dictator {N : ℕ} (g : (Fin N → Bool) → ℝ) (ρ : ℝ) (hd : IsDictator g) :
    expect (fun x => F9 (noiseOp ρ g x)) = F9 ρ := by
  rcases hd with ⟨i, hpos | hneg⟩
  · have hop : ∀ x, noiseOp ρ g x = if x i then ρ else -ρ := by
      intro x
      unfold noiseOp
      have h1 : (∑ y, noiseKernel ρ x y * g y) = ∑ y, noiseKernel ρ x y * (if y i then (1 : ℝ) else -1) :=
        Finset.sum_congr rfl fun y _ => by rw [hpos y]
      rw [h1, noiseOp_coord ρ i 1 x]
      cases x i <;> simp
    unfold expect
    simp_rw [hop]
    have hF : ∀ x : Fin N → Bool, F9 (if x i then ρ else -ρ) = F9 ρ := fun x => by
      cases h : x i <;> simp [h, F9_neg]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    field_simp
  · have hop : ∀ x, noiseOp ρ g x = if x i then -ρ else ρ := by
      intro x
      unfold noiseOp
      have h1 : (∑ y, noiseKernel ρ x y * g y) = ∑ y, noiseKernel ρ x y * (if y i then (-1 : ℝ) else -(-1)) :=
        Finset.sum_congr rfl fun y _ => by rw [hneg y, neg_neg]
      rw [h1, noiseOp_coord ρ i (-1) x]
      cases h : x i <;> simp [h]
    unfold expect
    simp_rw [hop]
    have hF : ∀ x : Fin N → Bool, F9 (if x i then -ρ else ρ) = F9 ρ := fun x => by
      cases h : x i <;> simp [h, F9_neg]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    field_simp

theorem solution :
    Q9AtNineBounded := by
  refine SymQStab.Nine.booleanToBounded ?_
  intro N f ρ hbal hbool hρ
  have h_nonneg_case : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ 1 →
      expect (fun x => F9 (noiseOp ρ' f x)) ≤ F9 ρ' := by
    intro ρ' hρ0 hρ1
    have hbdd : SymQStab.Spec.IsBounded f := fun x => by
      rcases hbool x with h | h <;> simp [h]
    rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · rw [SymQStab.Nine.endpointBoundaries.1 N f hbal hbdd]
    · rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
      · exact SymQStab.Nine.endpointBoundaries.2 N f hbal hbdd
      · obtain ⟨g', hg'_bal, hg'_bool, hg'_mono, hle⟩ :=
          SymQStab.Nine.monotoneRearrangementQ9 N f ρ' hbal hbool hρ_pos hρ_lt
        refine hle.trans ?_
        by_cases hd : IsDictator g'
        · rw [expect_F9_dictator g' ρ' hd]
        · exact (SymQStab.Nine.monotoneStrict N g' ρ' hg'_bal hg'_bool hg'_mono hd hρ_pos hρ_lt).le
  by_cases hρ_sign : 0 ≤ ρ
  · rw [abs_of_nonneg hρ_sign] at hρ ⊢
    exact h_nonneg_case ρ hρ_sign hρ
  · push_neg at hρ_sign
    rw [abs_of_neg hρ_sign] at hρ ⊢
    rw [← expect_F9_noiseOp_neg f ρ]
    exact h_nonneg_case (-ρ) (by linarith) hρ
