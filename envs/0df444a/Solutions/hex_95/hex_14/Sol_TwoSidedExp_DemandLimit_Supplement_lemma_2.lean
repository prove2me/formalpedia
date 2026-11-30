-- Prove2me | solution 1 for TwoSidedExp.DemandLimit.Supplement.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:45.852773+00:00
-- url     : https://prove2.me/submissions/a49d87ba-c37f-4b44-aa3b-b1d020fe8e97

import Mathlib
import Definitions.hex_d4.hex_45.Def_TwoSidedExp_DemandLimit_Setting

open Filter Topology MeasureTheory

open TwoSidedExp
open TwoSidedExp.DemandLimit

/-- Lemma 2, p. A4: having means means integrability on a probability space. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → ℝ) (hX : Integrable X μ) (hZ : Integrable Z μ)
    (hXpos : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hZpos : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (eps : ℝ) (heps : 0 < eps) :
    |(∫ ω, X ω / (eps + X ω + Z ω) ∂μ) -
        (∫ ω, X ω ∂μ) / (eps + (∫ ω, X ω ∂μ) + (∫ ω, Z ω ∂μ))| ≤
      ((eps + (∫ ω, Z ω ∂μ)) * (∫ ω, |X ω - (∫ ω, X ω ∂μ)| ∂μ) +
        (∫ ω, X ω ∂μ) * (∫ ω, |Z ω - (∫ ω, Z ω ∂μ)| ∂μ)) / eps ^ 2 := by
          set m := ∫ ω, X ω ∂μ with hm
          set n := ∫ ω, Z ω ∂μ with hn
          have hm0 : 0 ≤ m := integral_nonneg_of_ae hXpos
          have hn0 : 0 ≤ n := integral_nonneg_of_ae hZpos
          have key : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
              |x / (eps + x + z) - m / (eps + m + n)| ≤
                ((eps + n) * |x - m| + m * |z - n|) / eps ^ 2 := by
            intro x z hx hz
            have hD : 0 < eps + x + z := by linarith
            have hD' : 0 < eps + m + n := by linarith
            rw [div_sub_div _ _ hD.ne' hD'.ne', abs_div, abs_of_pos (mul_pos hD hD')]
            have hnum : x * (eps + m + n) - (eps + x + z) * m = (eps + n) * (x - m) - m * (z - n) := by
              ring
            rw [hnum]
            apply div_le_div₀
            · positivity
            · calc |(eps + n) * (x - m) - m * (z - n)|
                    ≤ |(eps + n) * (x - m)| + |m * (z - n)| := by
                      have := abs_add_le ((eps + n) * (x - m)) (-(m * (z - n)))
                      rwa [abs_neg, ← sub_eq_add_neg] at this
                _ = (eps + n) * |x - m| + m * |z - n| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ eps + n), abs_of_nonneg hm0]
            · positivity
            · rw [sq]
              exact mul_le_mul (by linarith) (by linarith) heps.le hD.le
          have hgm : AEStronglyMeasurable (fun ω => X ω / (eps + X ω + Z ω)) μ :=
            (hX.aemeasurable.div
              ((aemeasurable_const.add hX.aemeasurable).add hZ.aemeasurable)).aestronglyMeasurable
          have hg : Integrable (fun ω => X ω / (eps + X ω + Z ω)) μ := by
            refine Integrable.mono' (integrable_const (1:ℝ)) hgm ?_
            filter_upwards [hXpos, hZpos] with ω hx hz
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            rw [div_le_one (by linarith)]
            linarith
          have hXa : Integrable (fun ω => |X ω - m|) μ := (hX.sub (integrable_const m)).abs
          have hZa : Integrable (fun ω => |Z ω - n|) μ := (hZ.sub (integrable_const n)).abs
          have h1 : (∫ ω, X ω / (eps + X ω + Z ω) ∂μ) - m / (eps + m + n)
              = ∫ ω, (X ω / (eps + X ω + Z ω) - m / (eps + m + n)) ∂μ := by
            rw [integral_sub hg (integrable_const _), integral_const]
            simp
          have h2 : ∫ ω, ((eps + n) * |X ω - m| + m * |Z ω - n|) / eps ^ 2 ∂μ
              = ((eps + n) * (∫ ω, |X ω - m| ∂μ) + m * (∫ ω, |Z ω - n| ∂μ)) / eps ^ 2 := by
            rw [integral_div, integral_add (hXa.const_mul _) (hZa.const_mul _), integral_const_mul,
              integral_const_mul]
          rw [h1, ← h2]
          refine (abs_integral_le_integral_abs).trans ?_
          apply integral_mono_ae
          · exact (hg.sub (integrable_const _)).abs
          · exact ((hXa.const_mul _).add (hZa.const_mul _)).div_const _
          · filter_upwards [hXpos, hZpos] with ω hx hz
            exact key _ _ hx hz
