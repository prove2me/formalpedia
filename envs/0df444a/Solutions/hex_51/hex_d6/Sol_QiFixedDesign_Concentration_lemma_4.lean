-- Prove2me | solution 1 for QiFixedDesign.Concentration.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:05:05.928252+00:00
-- url     : https://prove2.me/submissions/c947b71b-4341-4e94-8604-3c1fbd3794fa

import Mathlib
import Definitions.hex_98.hex_7f.Def_QiFixedDesign_Concentration_LightTail

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

open QiFixedDesign.Concentration in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a A : ℝ) (hTail : LightTail μ a A) (hMean : ∫ u, u ∂μ = 0) :
    (∫⁻ u, ENNReal.ofReal (u ^ 2) ∂μ) ≤ ENNReal.ofReal (kappa a A) := by
  obtain ⟨ha, hA, hE⟩ := hTail
  have ha0 : 0 < a := by linarith
  -- pointwise: (|u|^a)^2/2 + 1 ≤ exp(|u|^a)
  have hpt : ∀ u : ℝ, ENNReal.ofReal ((u ^ 2) ^ a / 2) + 1 ≤
      ENNReal.ofReal (Real.exp (|u| ^ a)) := by
    intro u
    have hy : 0 ≤ |u| ^ a := Real.rpow_nonneg (abs_nonneg u) a
    have hsq : (u ^ 2) ^ a = (|u| ^ a) ^ 2 := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u),
        ← Real.rpow_mul (abs_nonneg u), mul_comm]
    have hq := Real.quadratic_le_exp_of_nonneg hy
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hsq]; linarith
  have hint : ∫⁻ u, ENNReal.ofReal ((u ^ 2) ^ a / 2) ∂μ + 1 ≤ ENNReal.ofReal A := by
    have := lintegral_mono (μ := μ) hpt
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at this
    exact this.trans (le_of_eq hE)
  have hint2 : ∫⁻ u, ENNReal.ofReal ((u ^ 2) ^ a) ∂μ ≤ ENNReal.ofReal (2 * (A - 1)) := by
    have h1 : ∫⁻ u, ENNReal.ofReal ((u ^ 2) ^ a / 2) ∂μ ≤ ENNReal.ofReal (A - 1) := by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
      exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top hint
    have h2 : ∫⁻ u, ENNReal.ofReal ((u ^ 2) ^ a) ∂μ =
        2 * ∫⁻ u, ENNReal.ofReal ((u ^ 2) ^ a / 2) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      congr 1; funext u
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
  -- Hölder with exponents a and a/(a-1), second factor 1
  have hpq : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
  have hmeas : AEMeasurable (fun u : ℝ => ENNReal.ofReal (u ^ 2)) μ := by fun_prop
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hmeas
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ] at hH
  have hrw : ∀ u : ℝ, ENNReal.ofReal (u ^ 2) ^ a = ENNReal.ofReal ((u ^ 2) ^ a) := fun u =>
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg u) ha0.le
  simp only [hrw] at hH
  refine hH.trans ?_
  unfold kappa
  rw [← ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]
  gcongr
