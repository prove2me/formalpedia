-- Prove2me | solution 1 for Auto.aux_TphiThree_aux_T_cast_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:31.383162+00:00
-- url     : https://prove2.me/submissions/0380ebb6-38ab-4c81-8d5e-4358f1ac727c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (fun x : ℝ ↦ (aux_sd_T f x : ℂ)) =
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
  unfold aux_sd_T Auto.aux_T
  rw [← hfun, hcast]
end Auto
