-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:15.092635+00:00
-- url     : https://prove2.me/submissions/6e4857ac-a540-4996-a647-cab71bd915d3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d4.hex_c3.Thm_Auto_phiThreeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (x : ℝ) :
    aux_mainBumpTwo_psi b k x = (C_absDerivFourierTPhiThreeLe 2)⁻¹ *
      windowBasedBumpFunctions.phiThree b k x := by
  simp [aux_mainBumpTwo_psi, smul_apply, phiThreeSchwartz_apply]
end Auto
