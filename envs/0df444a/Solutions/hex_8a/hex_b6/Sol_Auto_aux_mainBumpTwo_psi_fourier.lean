-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_psi_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:53.994509+00:00
-- url     : https://prove2.me/submissions/128d3460-6335-4e16-8ed5-ab930ef232ff

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_59.hex_45.Thm_Auto_aux_mainAuxOne_fourier_real_const_mul
public import Theorems.hex_7f.hex_ed.Thm_Auto_aux_mainBumpTwo_psi_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (aux_mainBumpTwo_psi b k x : ℂ)) xi =
      (((C_absDerivFourierTPhiThreeLe 2)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) xi := by
  rw [show (fun x : ℝ ↦ (aux_mainBumpTwo_psi b k x : ℂ)) =
      fun x ↦ (((C_absDerivFourierTPhiThreeLe 2)⁻¹ *
        windowBasedBumpFunctions.phiThree b k x : ℝ) : ℂ) by
        funext x
        norm_cast
        exact aux_mainBumpTwo_psi_apply b k x,
    aux_mainAuxOne_fourier_real_const_mul]
end Auto
