-- Prove2me | solution 1 for Auto.aux_leftBump_psi_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:53.303454+00:00
-- url     : https://prove2.me/submissions/b099e786-fd2c-4ee6-b2e9-ce0709299b9c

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
public import Theorems.hex_05.hex_d8.Thm_Auto_aux_leftBump_psi_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_leftBump_psi b x : ℂ)) xi =
      ((((2 : ℝ) ^ 14 * C_uniPair)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi := by
  rw [show (fun x : ℝ => (aux_leftBump_psi b x : ℂ)) =
      fun x => ((((2 : ℝ) ^ 14 * C_uniPair)⁻¹ *
        windowBasedBumpFunctions.thetaTilde b x : ℝ) : ℂ) by
        funext x
        rw [aux_leftBump_psi_apply],
    aux_mainAuxOne_fourier_real_const_mul]
end Auto
