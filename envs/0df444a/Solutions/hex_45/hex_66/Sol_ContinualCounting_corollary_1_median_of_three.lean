-- Prove2me | solution 1 for ContinualCounting.corollary_1_median_of_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:22:58.168843+00:00
-- url     : https://prove2.me/submissions/ea85f714-dfb9-482a-b623-f85f312bfc09

import Mathlib
import Definitions.hex_fc.hex_65.Def_ContinualCounting_median3

open MeasureTheory
open scoped ENNReal

namespace ContinualCounting

theorem median3_sq_le (a b c : ℝ) :
    median3 a b c ^ 2 ≤ |a| * |b| + |b| * |c| + |a| * |c| := by
  unfold median3
  have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    rcases le_total 0 a with h4 | h4 <;> rcases le_total 0 b with h5 | h5 <;>
    rcases le_total 0 c with h6 | h6 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, abs_of_nonneg,
      abs_of_nonpos, *] <;> nlinarith

theorem median3_enorm_sq_le (a b c : ℝ) :
    ‖median3 a b c‖ₑ ^ 2 ≤ ‖a‖ₑ * ‖b‖ₑ + ‖b‖ₑ * ‖c‖ₑ + ‖a‖ₑ * ‖c‖ₑ := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [sq_abs]
  exact median3_sq_le a b c

end ContinualCounting

open ContinualCounting in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Fin 3 → Ω → ℝ) (hmeas : ∀ k, Measurable (Z k))
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (Z k) (Z 0) P P) :
    ∫⁻ ω, ‖median3 (Z 0 ω) (Z 1 ω) (Z 2 ω)‖ₑ ^ 2 ∂P ≤ 3 * (∫⁻ ω, ‖Z 0 ω‖ₑ ∂P) ^ 2 := by
  have hE : ∀ k, ∫⁻ ω, ‖Z k ω‖ₑ ∂P = ∫⁻ ω, ‖Z 0 ω‖ₑ ∂P := fun k =>
    ((hid k).comp measurable_enorm).lintegral_eq
  have hpair : ∀ i j : Fin 3, i ≠ j →
      ∫⁻ ω, ‖Z i ω‖ₑ * ‖Z j ω‖ₑ ∂P = (∫⁻ ω, ‖Z 0 ω‖ₑ ∂P) ^ 2 := by
    intro i j hij
    have h := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (measurable_enorm.comp (hmeas i)) (measurable_enorm.comp (hmeas j))
      ((hindep.indepFun hij).comp measurable_enorm measurable_enorm)
    simp only [Pi.mul_apply, Function.comp_apply] at h
    rw [h, hE i, hE j, sq]
  calc ∫⁻ ω, ‖median3 (Z 0 ω) (Z 1 ω) (Z 2 ω)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (‖Z 0 ω‖ₑ * ‖Z 1 ω‖ₑ + ‖Z 1 ω‖ₑ * ‖Z 2 ω‖ₑ + ‖Z 0 ω‖ₑ * ‖Z 2 ω‖ₑ) ∂P :=
        lintegral_mono fun ω => median3_enorm_sq_le _ _ _
    _ = 3 * (∫⁻ ω, ‖Z 0 ω‖ₑ ∂P) ^ 2 := by
        rw [lintegral_add_right _ (by fun_prop : Measurable fun ω => ‖Z 0 ω‖ₑ * ‖Z 2 ω‖ₑ),
          lintegral_add_right _ (by fun_prop : Measurable fun ω => ‖Z 1 ω‖ₑ * ‖Z 2 ω‖ₑ),
          hpair 0 1 (by decide), hpair 1 2 (by decide), hpair 0 2 (by decide)]
        ring
