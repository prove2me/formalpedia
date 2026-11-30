-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_rescale_convolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:17.891273+00:00
-- url     : https://prove2.me/submissions/82c0eac8-3e3e-4439-a843-6fb2acfedcf6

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
    (f : RealPlane → ℝ) (v : RealPlane) (t : ℝ) (ht : 0 < t) :
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) =
      ∫ q : ℝ, f (v.1 - t * q, v.2 - t * q) * standardBump q := by
  let g : ℝ → ℝ := fun q => f (v.1 - t * q, v.2 - t * q) * standardBump q
  calc
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) =
        ∫ p : ℝ, t⁻¹ * g (t⁻¹ * p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [g, standardBumpRescale]
          field_simp
    _ = t⁻¹ * ∫ p : ℝ, g (t⁻¹ * p) := by
          rw [integral_const_mul]
    _ = t⁻¹ * (|(t⁻¹)⁻¹| * ∫ q : ℝ, g q) := by
          rw [Measure.integral_comp_mul_left]
          simp only [smul_eq_mul]
    _ = ∫ q : ℝ, f (v.1 - t * q, v.2 - t * q) * standardBump q := by
          dsimp [g]
          rw [inv_inv, abs_of_pos ht]
          field_simp
end Auto
