-- Prove2me | solution 1 for Auto.aux_mainBumpOne_T_cast_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:07.56553+00:00
-- url     : https://prove2.me/submissions/db5f021a-3a9f-4f18-a75b-205a1e536945

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (fun x : ℝ ↦ (Auto.aux_sd_T f x : ℂ)) =
      Auto.aux_T (fun x : ℝ ↦ (f x : ℂ)) := by
  funext x
  have hdiff : DifferentiableAt ℝ (fun y : ℝ => y * f y) x := by
    exact ((contDiff_id.mul hf).contDiffAt).differentiableAt (by norm_num)
  have hcast :
      deriv (fun y : ℝ => ((y * f y : ℝ) : ℂ)) x =
        ((deriv (fun y : ℝ => y * f y) x : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_const x Complex.ofRealCLM).clm_apply hdiff.hasDerivAt).deriv
  have hfun : (fun y : ℝ => ((y * f y : ℝ) : ℂ)) =
      Auto.multiplicationOperatorX
        (fun y : ℝ => (f y : ℂ)) := by
    funext y
    simp [Auto.multiplicationOperatorX]
  unfold Auto.aux_sd_T
    Auto.aux_T
  rw [← hfun, hcast]
end Auto
