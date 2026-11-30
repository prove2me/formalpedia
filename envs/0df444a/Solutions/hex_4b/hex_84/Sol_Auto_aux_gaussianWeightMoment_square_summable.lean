-- Prove2me | solution 1 for Auto.aux_gaussianWeightMoment_square_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:55:50.35281+00:00
-- url     : https://prove2.me/submissions/97a3c62a-aee5-4f0a-8ea9-5087866dec68

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 : ℕ) * (17 / 24 : ℝ) ^ a) := by
  let r : ℝ := 17 / 24
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    norm_num [Real.norm_eq_abs]
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  have h₂ := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
  have hsum := (h₂.mul_left (2 : ℝ)).sub h₁
  apply hsum.summable.congr
  intro a
  norm_num [Nat.cast_choose_two]
  ring
end Auto
