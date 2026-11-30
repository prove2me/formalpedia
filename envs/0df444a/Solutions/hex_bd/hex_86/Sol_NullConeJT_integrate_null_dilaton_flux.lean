-- Prove2me | solution 1 for NullConeJT.integrate_null_dilaton_flux
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:37:52.376434+00:00
-- url     : https://prove2.me/submissions/aba4004a-162d-46b0-8da4-588de1774ed3

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem solution (U : ℝ) (nonneg : 0 ≤ U) (Φ slope matterSlope : ℝ → ℝ)
    (dΦ : ∀ t ∈ Icc 0 U, HasDerivAt Φ (slope t) t)
    (regularSlope : ContinuousOn slope (Icc 0 U))
    (regularMatterSlope : ContinuousOn matterSlope (Icc 0 U))
    (constraint : ∀ t ∈ Ioo 0 U, HasDerivAt slope (-((matterSlope t) ^ 2)) t) :
    Φ U - (Φ 0 + U * slope 0) = -(∫ t in 0..U, (U - t) * (matterSlope t) ^ 2) ∧
    Φ U ≤ Φ 0 + U * slope 0 := by
  let F := fun t : ℝ => Φ t + (U - t) * slope t
  let flux := fun t : ℝ => (U - t) * (matterSlope t) ^ 2
  have cΦ : ContinuousOn Φ (Icc 0 U) := fun t ht => (dΦ t ht).continuousAt.continuousWithinAt
  have cweight : ContinuousOn (fun t : ℝ => U - t) (Icc 0 U) :=
    continuousOn_const.sub continuousOn_id
  have cF : ContinuousOn F (Icc 0 U) := cΦ.add (cweight.mul regularSlope)
  have cflux : ContinuousOn flux (Icc 0 U) := cweight.mul (regularMatterSlope.pow 2)
  have derivF (t : ℝ) (ht : t ∈ Ioo 0 U) : HasDerivAt F (-(flux t)) t := by
    have hweight : HasDerivAt (fun x : ℝ => U - x) (-1) t := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id t).neg.const_add U)
    have h := (dΦ t ⟨ht.1.le, ht.2.le⟩).add (hweight.mul (constraint t ht))
    refine h.congr_deriv ?_
    dsimp [flux]
    ring
  have hint : IntervalIntegrable (fun t => -(flux t)) volume 0 U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le nonneg]
    exact cflux.neg
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le nonneg cF derivF hint
  rw [intervalIntegral.integral_neg] at integral
  have result : Φ U - (Φ 0 + U * slope 0) = -(∫ t in 0..U, flux t) := by
    simpa [F] using integral.symm
  have hflux : 0 ≤ ∫ t in 0..U, flux t :=
    intervalIntegral.integral_nonneg nonneg fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
  exact ⟨result, by linarith⟩
