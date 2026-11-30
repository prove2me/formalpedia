-- Prove2me | solution 1 for Auto.aux_standardBumpRescale_translation_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:53.768718+00:00
-- url     : https://prove2.me/submissions/e9e8e45d-0b31-49d5-84d1-1ee35fab62f8

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (t q : ℝ) (ht : 0 < t) :
    (∫ y : ℝ, |standardBumpRescale t (y - q) - standardBumpRescale t y|) =
      ∫ z : ℝ, |standardBump (z - q / t) - standardBump z| := by
  let g : ℝ → ℝ := fun z => |standardBump (z - q / t) - standardBump z|
  calc
    (∫ y : ℝ, |standardBumpRescale t (y - q) - standardBumpRescale t y|) =
        ∫ y : ℝ, t⁻¹ * g (t⁻¹ * y) := by
          apply integral_congr_ae
          filter_upwards [] with y
          dsimp [g, standardBumpRescale]
          have htinv : 0 < t⁻¹ := inv_pos.mpr ht
          rw [← mul_sub, abs_mul, abs_of_pos htinv]
          congr 1
          congr 2; field_simp
    _ = t⁻¹ * ∫ y : ℝ, g (t⁻¹ * y) := by
          rw [integral_const_mul]
    _ = t⁻¹ * (|(t⁻¹)⁻¹| * ∫ z : ℝ, g z) := by
          rw [Measure.integral_comp_mul_left]
          simp only [smul_eq_mul]
    _ = ∫ z : ℝ, |standardBump (z - q / t) - standardBump z| := by
          dsimp [g]
          rw [inv_inv, abs_of_pos ht]
          calc
            t⁻¹ * (t * ∫ z : ℝ, |standardBump (z - q / t) - standardBump z|) =
                (t⁻¹ * t) * ∫ z : ℝ, |standardBump (z - q / t) - standardBump z| := by ring
            _ = ∫ z : ℝ, |standardBump (z - q / t) - standardBump z| := by
                rw [inv_mul_cancel₀ ht.ne', one_mul]
end Auto
