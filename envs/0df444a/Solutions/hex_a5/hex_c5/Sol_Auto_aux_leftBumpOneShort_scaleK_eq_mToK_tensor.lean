-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_scaleK_eq_mToK_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:32.776219+00:00
-- url     : https://prove2.me/submissions/9e7f4425-f8a3-4747-9749-8430f92c76b0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6b.hex_a5.Thm_Auto_aux_mainAuxOne_windowSchwartz_apply
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_aToLambda_mToK_oneTensorSquare_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t) :
    aux_leftBumpOneShort_scaleK s psi t = fun z => t⁻¹ *
      mToK 1 (by omega)
        (fun y : RealVector 1 × RealVector 1 =>
          aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.1 0) *
            aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.2 0)) z := by
  funext z
  unfold aux_leftBumpOneShort_scaleK
  rw [Auto.aux_aToLambda.mToK_oneTensorSquare_eq]
  rw [aux_mainAuxOne_windowSchwartz_apply, aux_mainAuxOne_windowSchwartz_apply]
  simp only [Auto.aux_bf_realRescaled, aux_windowRescale]
  ring
end Auto
