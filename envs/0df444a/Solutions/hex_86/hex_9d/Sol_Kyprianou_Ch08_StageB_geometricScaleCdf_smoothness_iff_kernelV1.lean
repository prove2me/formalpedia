-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.geometricScaleCdf_smoothness_iff_kernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:24.62909+00:00
-- url     : https://prove2.me/submissions/81d3ca54-bc91-4f1f-9b2d-41dabac2dff6

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0c.hex_9c.Thm_Kyprianou_Ch08_StageB_nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1
import Theorems.hex_18.hex_1c.Thm_Kyprianou_Ch08_StageB_geometricCdf_constant_of_zeroKernelV1
import Theorems.hex_0c.hex_1c.Thm_Kyprianou_Ch08_StageB_positiveDensity_contDiffOn_iff_cumulativeV1
import Theorems.hex_88.hex_81.Thm_Kyprianou_Ch08_StageB_positiveCumulative_hasDerivAtV1
import Theorems.hex_4d.hex_99.Thm_Kyprianou_Ch08_StageB_continuousGeometricRenewalDensityV1
import Theorems.hex_ac.hex_cb.Thm_Kyprianou_Ch08_StageB_weightedAntitoneCausalKernelBoundedVariationV1
import Theorems.hex_52.hex_04.Thm_Kyprianou_Ch08_StageB_weightedGeometricRenewalDensity_boundedVariationV1
import Theorems.hex_a0.hex_59.Thm_Kyprianou_Ch08_StageB_continuousKernel_of_C1_geometricCdfV1
import Theorems.hex_dd.hex_a8.Thm_Kyprianou_Ch08_StageB_geometricRenewalDensity_contDiffOn_iffV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (κ U : ℝ → ℝ) (G : Measure ℝ) [IsFiniteMeasure G] (ρ : ℝ)
    (hκm : Measurable κ) (hκI : Integrable κ volume)
    (hκz : ∀ x ≤ 0, κ x = 0) (hκp : ∀ x, 0 ≤ κ x)
    (hκA : AntitoneOn κ (Ioi (0 : ℝ)))
    (hρ : (∫ x : ℝ, κ x) = ρ) (hρsmall : ρ < (1 : ℝ)/2)
    (hU0 : ContinuousOn U (Ici (0 : ℝ))) (hU : IsScaleMeasure U G)
    (hCDF : ∀ x ≥ 0, U x = (G (Iic x)).toReal)
    (M : ℕ → Measure ℝ) (hG : G = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (n : ℕ) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n κ (Ioi (0 : ℝ)) := by
  have hρn : 0 ≤ ρ := hρ ▸ integral_nonneg hκp
  have hρlt : ρ < 1 := hρsmall.trans (by norm_num)
  rcases hρn.eq_or_lt with hz | hp
  · have hκeq := nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1 κ hκI hκp hκz hκA (hρ.trans hz.symm)
    have h1 := geometricCdf_constant_of_zeroKernelV1 κ U G M hκeq hG hM0 hMrec hCDF
    have hUc : ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) :=
      contDiffOn_const.congr (fun x hx => h1 x (show 0 < x from hx).le)
    have hκc : ContDiffOn ℝ n κ (Ioi (0 : ℝ)) := by
      rw [hκeq]
      exact contDiffOn_const
    exact iff_of_true hUc hκc
  have hUm : MonotoneOn U (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    rw [hCDF a ha, hCDF b hb]
    exact ENNReal.toReal_mono (measure_ne_top G _) (measure_mono (Iic_subset_Iic.mpr hab))
  have hκmass : (∫ x in Ioi (0 : ℝ), κ x) = ρ := by
    have heq : (Ioi (0 : ℝ)).indicator κ = κ := by
      funext x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hκz x (le_of_not_gt hx)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, heq]
    exact hρ
  have hW (x : ℝ) (hx : 0 < x) : U x - U 0 = (1 : ℝ) * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal := by
    rw [one_mul, ← hG, hU.2.2 0 x le_rfl hx.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hUm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le))]
  have hTransfer (hκc : ContinuousOn κ (Ioi (0 : ℝ))) :
      ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) ↔ ContDiffOn ℝ n κ (Ioi (0 : ℝ)) := by
    obtain ⟨R, hRm, hRI, hRc, hRp, hRz, hRmass, ⟨B,hB,hRb⟩, hReq, hCU⟩ :=
      continuousGeometricRenewalDensityV1 κ U ρ 1 hp hρlt hκc hκm hκA hκz hκp
        hκI.integrableOn hκmass M hM0 hMrec hW
    have hKV := weightedAntitoneCausalKernelBoundedVariationV1 κ hκI hκp hκz hκA
    have hKnorm : (∫ x : ℝ, ‖κ x‖) < 1 := by
      simp_rw [Real.norm_of_nonneg (hκp _)]
      exact hρ.trans_lt hρlt
    have hRV := weightedGeometricRenewalDensity_boundedVariationV1 κ R hκm hRm hκI hRI hκp
      (hρ.trans_lt hρlt) hKV B hB (fun x => by simpa only [Real.norm_eq_abs] using hRb x) hReq
    have hRnorm : (∫ x : ℝ, ‖R x‖) < 1 := by
      simp_rw [Real.norm_of_nonneg (hRp _)]
      rw [hRmass, div_lt_iff₀ (sub_pos.mpr hρlt), one_mul]
      linarith
    have hUD := positiveCumulative_hasDerivAtV1 U R (U 0) hRm hRc (fun x _ => hRI.intervalIntegrable)
      (fun x hx => by simpa only [one_mul] using hCU x hx)
    exact (positiveDensity_contDiffOn_iff_cumulativeV1 U R n hUD).trans
      (geometricRenewalDensity_contDiffOn_iffV1 κ R n hκm hRm hκI hRI hκz hRz
        hKnorm hRnorm hκc hRc hKV hRV (funext hReq))
  constructor
  · intro h
    have h1 : ContDiffOn ℝ 1 U (Ioi (0 : ℝ)) :=
      h.of_le (by simpa only [add_zero, zero_add, add_comm (1 : ℕ∞ω)] using
        (add_le_add_right (show (0 : ℕ∞ω) ≤ n from zero_le) (1 : ℕ∞ω)))
    have hκc := continuousKernel_of_C1_geometricCdfV1 κ U G hκm hκI hκz hκp hκA
      hU0 hUm hU M hG hM0 hMrec h1
    exact (hTransfer hκc).1 h
  · intro h
    exact (hTransfer h.continuousOn).2 h
