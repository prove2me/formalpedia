-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_amplitude_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:18.547804+00:00
-- url     : https://prove2.me/submissions/1477f2fe-324a-4258-9589-770d94fea195

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_61.hex_7d.Thm_Auto_aux_leftBumpOneShortTwo_fourier_contDiff
public import Theorems.hex_97.hex_79.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_contDiff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) :
    ContDiff ℝ 2 (aux_leftBumpOneShortTwo_amplitude b k) := by
  let L : ℝ → ℂ := fun y => 2 * Real.pi * Complex.I * (y : ℂ)
  let X : ℝ → ℂ := fun y => (y : ℂ)
  let H : ℝ → ℂ := aux_leftBumpOneShortTwo_fourier b
  have hL : ContDiff ℝ 2 L := by
    dsimp [L]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hX : ContDiff ℝ 2 X := by
    dsimp [X]
    exact Complex.ofRealCLM.contDiff
  have hH : ContDiff ℝ 2 H := (aux_leftBumpOneShortTwo_fourier_contDiff b).of_le (by norm_num)
  have hHd : ContDiff ℝ 2 (deriv H) := by
    dsimp [H]
    exact aux_leftBumpOneShortTwo_fourier_deriv_contDiff b
  have hc : ContDiff ℝ 2 (fun _ : ℝ => ((2 : ℂ) ^ k)) := contDiff_const
  have hmain : ContDiff ℝ 2 (fun x => L x * H x -
      ((2 : ℂ) ^ k) * (X x * deriv H x)) :=
    (hL.mul hH).sub (hc.mul (hX.mul hHd))
  have hfun : aux_leftBumpOneShortTwo_amplitude b k = fun x => L x * H x -
      ((2 : ℂ) ^ k) * (X x * deriv H x) := by
    funext x
    dsimp [aux_leftBumpOneShortTwo_amplitude, L, X, H]
    rw [iteratedDeriv_one]
    ring
  rw [hfun]
  exact hmain
end Auto
