-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_T_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:50.147728+00:00
-- url     : https://prove2.me/submissions/59186701-df20-4b61-a150-7dd283a7ea5e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_90.hex_73.Thm_Auto_aux_mainBumpTwo_phiThree_T_deriv_zero_outside
public import Theorems.hex_bd.hex_2a.Thm_Auto_absDerivFourierTPhiThreeLe


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi‖ ≤
      C_absDerivFourierTPhiThreeLe 2 := by
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have habs : |xi| ≤ 1 := abs_le.mpr hxi
    exact (absDerivFourierTPhiThreeLe b m hm k xi habs).trans
      (by interval_cases m <;>
        norm_num [C_absDerivFourierTPhiThreeLe,
          C_absDerivFourierPhiThreeLe, C_uniPair])
  · rw [aux_mainBumpTwo_phiThree_T_deriv_zero_outside b k m xi hxi]
    norm_num [C_absDerivFourierTPhiThreeLe, C_absDerivFourierPhiThreeLe,
      C_uniPair]
end Auto
