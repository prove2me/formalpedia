-- Prove2me | solution 1 for Helfgott.T2_le_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:45:36.11681+00:00
-- url     : https://prove2.me/submissions/b819a362-50d8-4015-8bbf-c858132031b8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num
import Theorems.hex_41.hex_27.Thm_Helfgott_T2_le_small_book
import Theorems.hex_66.hex_5e.Thm_Helfgott_abs_T2_sub_le_book
import Theorems.hex_d2.hex_5e.Thm_Helfgott_integrableOn_g2_Ioc_book
import Theorems.hex_b6.hex_8f.Thm_Helfgott_I_J_XX_book
import Theorems.hex_33.hex_75.Thm_Helfgott_tail_integral_le_book

open Real Finset MeasureTheory
open TernaryGoldbach.MinorArcs

theorem intG2_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => g2 y / y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mul_bdd (Helfgott.integrableOn_g2_Ioc_book a b (by linarith))
    (by fun_prop : Measurable fun y : ℝ => y⁻¹).aestronglyMeasurable (c := 1)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => by
      have : 1 < y := lt_of_le_of_lt ha hy.1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this.le))
    |>.congr (Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv])

theorem intAbsG2 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => |g2 y|) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (Helfgott.integrableOn_g2_Ioc_book a b (ha.trans hab)).abs

theorem intAbsG2_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => |g2 y| / y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mul_bdd (Helfgott.integrableOn_g2_Ioc_book a b (by linarith)).abs
    (by fun_prop : Measurable fun y : ℝ => y⁻¹).aestronglyMeasurable (c := 1)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => by
      have : 1 < y := lt_of_le_of_lt ha hy.1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this.le))
  |>.congr (Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv])

theorem solution {S : ℝ} (hS : 16 ≤ S) : T2 S ≤ 0.37273 := by
  rcases lt_or_ge S 10000 with h | h
  · exact Helfgott.T2_le_small_book hS h
  have hS0 : 0 < S := by linarith
  have hT := Helfgott.abs_T2_sub_le_book (show (1 : ℝ) ≤ S by linarith)
  have hT' : T2 S ≤ 1 / 4 * (∫ y in (1 : ℝ)..S, g2 y / y) + S⁻¹ * ∫ y in (1 : ℝ)..S, |g2 y| :=
    sub_le_iff_le_add'.1 (abs_le.1 hT).2
  obtain ⟨hI, hJ⟩ := Helfgott.I_J_XX_book
  have htail := Helfgott.tail_integral_le_book h
  -- split at `10⁴`
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (intG2_div le_rfl (by norm_num : (1 : ℝ) ≤ 10000))
    (intG2_div (by norm_num) h)
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (intAbsG2 zero_le_one (by norm_num : (1 : ℝ) ≤ 10000))
    (intAbsG2 (by norm_num) h)
  have h3 : ∫ y in (10000 : ℝ)..S, g2 y / y ≤ ∫ y in (10000 : ℝ)..S, |g2 y| / y :=
    intervalIntegral.integral_mono_on h (intG2_div (by norm_num) h)
      (intAbsG2_div (by norm_num) h) fun y hy =>
        div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hy.1])
  have h4 : S⁻¹ * ∫ y in (10000 : ℝ)..S, |g2 y| ≤ ∫ y in (10000 : ℝ)..S, |g2 y| / y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h ((intAbsG2 (by norm_num) h).const_mul _)
      (intAbsG2_div (by norm_num) h) fun y hy => ?_
    have hy0 : 0 < y := by linarith [hy.1]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hy0 hy.2
  have h5 : S⁻¹ * ∫ y in (1 : ℝ)..10000, |g2 y| ≤ (∫ y in (1 : ℝ)..10000, |g2 y|) / 10000 := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (intervalIntegral.integral_nonneg (by norm_num)
      fun y _ => abs_nonneg _) (by norm_num) h
  rw [← e1, ← e2] at hT'
  -- the numbers
  have hD : (D : ℝ) = 10 ^ 30 := by norm_num [D]
  rw [hD] at hI hJ
  have hIf : ((Ifin : ℤ) : ℝ) = 1442305043071741356929337106029717587029646414197648482569251 := by
    norm_num [Ifin]
  have hJf : ((Jfin : ℕ) : ℝ) = 9218553783470309560072038260070108962893361103201224033363762 := by
    norm_num [Jfin]
  rw [hIf] at hI
  rw [hJf] at hJ
  have hI' : ∫ y in (1 : ℝ)..10000, g2 y / y ≤ 1.4423050431 := by
    have := (le_div_iff₀' (by norm_num : (0 : ℝ) < (10 ^ 30) ^ 2)).2 hI
    refine this.trans ?_
    norm_num
  have hJ' : ∫ y in (1 : ℝ)..10000, |g2 y| ≤ 9.2185538 := by
    have := (le_div_iff₀' (by norm_num : (0 : ℝ) < (10 ^ 30) ^ 2)).2 hJ
    refine this.trans ?_
    norm_num
  rw [mul_add, mul_add] at hT'
  linarith
