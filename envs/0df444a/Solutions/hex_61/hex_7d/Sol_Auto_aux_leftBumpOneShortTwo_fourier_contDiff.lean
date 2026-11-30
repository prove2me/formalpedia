-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_fourier_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:11.60789+00:00
-- url     : https://prove2.me/submissions/73241739-feab-4233-92b1-0b030887418b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    ContDiff ℝ 3 (aux_leftBumpOneShortTwo_fourier b) := by
  let Theta : SchwartzMap ℝ ℂ :=
    (thetaTildeSchwartz b).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hTheta : (Theta : ℝ → ℂ) = fun x : ℝ =>
      (windowBasedBumpFunctions.thetaTilde b x : ℂ) := by
    funext x
    simp [Theta, thetaTildeSchwartz_apply, SchwartzMap.postcompCLM_apply]
  have hs : ContDiff ℝ 3 (FourierTransform.fourier Theta : ℝ → ℂ) :=
    (FourierTransform.fourier Theta).smooth 3
  rw [SchwartzMap.fourier_coe, hTheta] at hs
  simpa [aux_leftBumpOneShortTwo_fourier] using hs
end Auto
