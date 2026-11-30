-- Prove2me | solution 1 for Auto.caseOne_within_inv_sqrt_two_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:11.886968+00:00
-- url     : https://prove2.me/submissions/2fbb4921-927b-411e-b799-3d839f669766

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d3.hex_85.Thm_Auto_aux_spacedSequence_le_succ


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a) :
    WithinSequenceDistance a (fun j => (Real.sqrt 2)⁻¹ * a j) 1 := by
  have hsqrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_two : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hinv_one : (Real.sqrt 2)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ hsqrt_pos).2 hsqrt_one
  intro j
  constructor
  · have hmul : Real.sqrt 2 * a (j - 1) ≤ a j := by
      calc
        Real.sqrt 2 * a (j - 1) ≤ 2 * a (j - 1) :=
          mul_le_mul_of_nonneg_right hsqrt_two (le_of_lt (ha (j - 1)).1)
        _ ≤ a ((j - 1) + 1) := (ha (j - 1)).2
        _ = a j := by congr 1; ring
    have hdiv : a (j - 1) ≤ a j / Real.sqrt 2 :=
      (le_div_iff₀ hsqrt_pos).2 (by simpa [mul_comm] using hmul)
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  · calc
      (Real.sqrt 2)⁻¹ * a j ≤ a j := by
        rw [← one_mul (a j)]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hinv_one (le_of_lt (ha j).1)
      _ ≤ a (j + 1) := aux_spacedSequence_le_succ ha j
end Auto
