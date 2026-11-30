-- Prove2me | solution 1 for Auto.aux_intervalDensity_convolution_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:40.35334+00:00
-- url     : https://prove2.me/submissions/662a4a7f-fc09-46e9-a1f4-16b1bf9e1d54

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ) (hf : Continuous f)
    (r x : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun y : ℝ => (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        aux_standardBumpIntervalDensity r) y)
      ((f (x + r) - f (x - r)) / (2 * r)) x := by
  have hwindow : HasDerivAt (fun y : ℝ => ∫ t : ℝ in y - r..y + r, f t)
      (f (x + r) - f (x - r)) x := by
    let F : ℝ → ℝ := fun u => ∫ t : ℝ in 0..u, f t
    have hFplus : HasDerivAt F (f (x + r)) (x + r) := by
      exact intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 (x + r))
        (hf.stronglyMeasurableAtFilter volume (nhds (x + r)))
        hf.continuousAt
    have hFminus : HasDerivAt F (f (x - r)) (x - r) := by
      exact intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 (x - r))
        (hf.stronglyMeasurableAtFilter volume (nhds (x - r)))
        hf.continuousAt
    have hplus : HasDerivAt (fun y : ℝ => F (y + r)) (f (x + r)) x := by
      have hinner : HasDerivAt (fun y : ℝ => y + r) 1 x := by
        simpa using (hasDerivAt_id x).add_const r
      have hcomp : HasDerivAt (F ∘ fun y : ℝ => y + r) (f (x + r) * 1) x :=
        HasDerivAt.comp x hFplus hinner
      simpa [Function.comp_def] using hcomp
    have hminus : HasDerivAt (fun y : ℝ => F (y - r)) (f (x - r)) x := by
      have hinner : HasDerivAt (fun y : ℝ => y - r) 1 x := by
        simpa using (hasDerivAt_id x).sub_const r
      have hcomp : HasDerivAt (F ∘ fun y : ℝ => y - r) (f (x - r) * 1) x :=
        HasDerivAt.comp x hFminus hinner
      simpa [Function.comp_def] using hcomp
    have heq : (fun y : ℝ => ∫ t : ℝ in y - r..y + r, f t) =
        ((fun y : ℝ => F (y + r)) - fun y : ℝ => F (y - r)) := by
      funext y
      dsimp [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable 0 (y - r)) (hf.intervalIntegrable (y - r) (y + r))
      linarith
    rw [heq]
    exact hplus.sub hminus
  have hconv : (fun y : ℝ => (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity r) y) =
      fun y : ℝ => (2 * r)⁻¹ * ∫ t : ℝ in y - r..y + r, f t := by
    funext y
    rw [MeasureTheory.convolution_mul_swap]
    unfold aux_standardBumpIntervalDensity
    have hpoint : (fun t : ℝ => f (y - t) * ((2 * r)⁻¹ *
        Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) t)) =
        fun t : ℝ => (2 * r)⁻¹ *
          Set.indicator (Set.Icc (-r) r) (fun t => f (y - t)) t := by
      funext t
      by_cases ht : t ∈ Set.Icc (-r) r <;> simp [ht] ; ring
    rw [hpoint, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    calc
      ∫ t : ℝ in Set.Icc (-r) r, f (y - t) =
          ∫ t : ℝ in Set.Ioc (-r) r, f (y - t) := integral_Icc_eq_integral_Ioc
      _ = ∫ t : ℝ in -r..r, f (y - t) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫ t : ℝ in y - r..y + r, f t := by
        simpa only [sub_neg_eq_add] using
          intervalIntegral.integral_comp_sub_left (a := -r) (b := r) f y
  rw [hconv]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hwindow.const_mul ((2 * r)⁻¹)
end Auto
