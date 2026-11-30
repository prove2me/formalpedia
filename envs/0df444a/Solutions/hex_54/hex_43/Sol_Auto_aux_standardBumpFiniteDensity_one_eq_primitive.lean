-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_one_eq_primitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:56.654436+00:00
-- url     : https://prove2.me/submissions/aa2c141b-04b9-4efc-b51c-8d8f6f7ef857

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_13.hex_b8.Thm_Auto_aux_standardBumpBaseDensity_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    aux_standardBumpFiniteDensity 1 x = (2 * aux_standardBumpRadius 0)⁻¹ *
      ((∫ t : ℝ in 0..x + aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..x - aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) := by
  rw [show aux_standardBumpFiniteDensity 1 =
      aux_standardBumpBaseDensity ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        aux_standardBumpIntervalDensity (aux_standardBumpRadius 0) by rfl]
  rw [MeasureTheory.convolution_mul_swap]
  have hpoint : (fun t : ℝ => aux_standardBumpBaseDensity (x - t) *
      aux_standardBumpIntervalDensity (aux_standardBumpRadius 0) t) =
      fun t : ℝ => (2 * aux_standardBumpRadius 0)⁻¹ *
        Set.indicator (Set.Icc (-(aux_standardBumpRadius 0)) (aux_standardBumpRadius 0))
          (fun t => aux_standardBumpBaseDensity (x - t)) t := by
    funext t
    by_cases ht : t ∈ Set.Icc (-(aux_standardBumpRadius 0)) (aux_standardBumpRadius 0)
    · simp [aux_standardBumpIntervalDensity, ht]
      ring
    · simp [aux_standardBumpIntervalDensity, ht]
  rw [hpoint, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1
  calc
    ∫ t : ℝ in Set.Icc (-(aux_standardBumpRadius 0)) (aux_standardBumpRadius 0),
        aux_standardBumpBaseDensity (x - t) =
        ∫ t : ℝ in Set.Ioc (-(aux_standardBumpRadius 0)) (aux_standardBumpRadius 0),
          aux_standardBumpBaseDensity (x - t) := integral_Icc_eq_integral_Ioc
    _ = ∫ t : ℝ in -(aux_standardBumpRadius 0)..aux_standardBumpRadius 0,
        aux_standardBumpBaseDensity (x - t) := by
      rw [intervalIntegral.integral_of_le (by linarith [aux_standardBumpRadius_pos 0])]
    _ = ∫ t : ℝ in x - aux_standardBumpRadius 0..x + aux_standardBumpRadius 0,
        aux_standardBumpBaseDensity t := by
      simpa only [sub_neg_eq_add] using
        intervalIntegral.integral_comp_sub_left (a := -(aux_standardBumpRadius 0))
          (b := aux_standardBumpRadius 0) aux_standardBumpBaseDensity x
    _ = (∫ t : ℝ in 0..x + aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..x - aux_standardBumpRadius 0, aux_standardBumpBaseDensity t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (show IntervalIntegrable aux_standardBumpBaseDensity volume
          0 (x - aux_standardBumpRadius 0) from
            aux_standardBumpBaseDensity_integrable.intervalIntegrable)
        (show IntervalIntegrable aux_standardBumpBaseDensity volume
          (x - aux_standardBumpRadius 0) (x + aux_standardBumpRadius 0) from
            aux_standardBumpBaseDensity_integrable.intervalIntegrable)
      linarith
end Auto
