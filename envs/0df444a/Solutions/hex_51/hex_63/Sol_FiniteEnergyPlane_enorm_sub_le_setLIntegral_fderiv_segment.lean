-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_sub_le_setLIntegral_fderiv_segment
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:24:46.901292+00:00
-- url     : https://prove2.me/submissions/3e7b32cf-2c1a-46ba-bdfb-caf60db248ea

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem rk1a_seg_mem_ball {x z : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : x + t • (z - x) ∈ ball (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff] at hz ⊢
  have he : x + t • (z - x) = (1 - t) • x + t • z := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [he]
  calc ‖(1 - t) • x + t • z‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
    _ < 1 := by nlinarith [norm_nonneg x, norm_nonneg z]

/-- Fundamental theorem of calculus along a segment of the closed disk. -/
theorem rk1a_main {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) {x z : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z - u x‖ₑ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (z - x))‖ₑ * ‖z - x‖ₑ := by
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall])
  have hDc : ContinuousOn (fderivWithin ℝ u (closedBall 0 1)) (closedBall 0 1) :=
    hu.continuousOn_fderivWithin hU le_rfl
  set seg : ℝ → ℂ := fun t => x + t • (z - x) with hseg
  have hsegc : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
  have hmaps : MapsTo seg (Icc 0 1) (closedBall 0 1) := fun t ht =>
    (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem hx (ball_subset_closedBall hz) ht
  set g' : ℝ → ℂ := fun t => fderivWithin ℝ u (closedBall 0 1) (seg t) (z - x) with hg'
  have hg'c : ContinuousOn g' (Icc 0 1) :=
    (hDc.comp hsegc.continuousOn hmaps).clm_apply continuousOn_const
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, seg t ∈ ball (0 : ℂ) 1 := fun t ht =>
    rk1a_seg_mem_ball hx hz ht.1 ht.2.le
  have hfd : ∀ t ∈ Ioo (0 : ℝ) 1,
      fderiv ℝ u (seg t) = fderivWithin ℝ u (closedBall 0 1) (seg t) := fun t ht =>
    (fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds (hball t ht))
      ball_subset_closedBall)).symm
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => u (seg t)) (g' t) t := by
    intro t ht
    have hdu : DifferentiableAt ℝ u (seg t) :=
      (hu.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds (hball t ht))
        ball_subset_closedBall)).differentiableAt (by norm_num)
    have hs : HasDerivAt seg ((1 : ℝ) • (z - x)) t :=
      (HasDerivAt.smul_const (hasDerivAt_id t) (z - x)).const_add x
    rw [one_smul] at hs
    have := hdu.hasFDerivAt.comp_hasDerivAt t hs
    rw [hg']
    simp only at this ⊢
    rw [← hfd t ht]
    exact this
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((hu.continuousOn.comp hsegc.continuousOn hmaps)) hderiv (hg'c.intervalIntegrable_of_Icc
      zero_le_one)
  have h0 : seg 0 = x := by simp [hseg]
  have h1 : seg 1 = z := by simp [hseg]
  simp only [Function.comp, h0, h1] at hFTC
  rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  rw [hg']
  simp only
  rw [← hfd t ht]
  exact ContinuousLinearMap.le_opENorm _ _

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) {x z : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z - u x‖ₑ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (z - x))‖ₑ * ‖z - x‖ₑ :=
  rk1a_main hu hx hz
