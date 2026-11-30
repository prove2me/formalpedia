-- Prove2me | solution 1 for DimdPolyLEAN.evalPkappa_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:33:14.76833+00:00
-- url     : https://prove2.me/submissions/587671b5-8350-4926-8606-7300eb845aee

module
public import Definitions.hex_f4.hex_fd.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ImportedAnalyticInputs
public import Definitions.hex_33.hex_00.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_Definitions
public import Definitions.hex_85.hex_ef.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ImportedAnalyticInputs
public import Definitions.hex_23.hex_25.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ProductBasisAndAnnuli
public import Definitions.hex_8e.hex_0a.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermitek_TrueLevelBasis
public import Mathlib.Tactic.NormNum.Parity
public import Definitions.hex_9b.hex_7b.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_TensorBasis
public import Theorems.hex_08.hex_86.Thm_DimdPolyLEAN_evalPkappa_add
public import Theorems.hex_62.hex_27.Thm_DimdPolyLEAN_evalPkappa_smul
public import Theorems.hex_eb.hex_ca.Thm_HermitekLEAN_hermiteCoeff_phi0
public import Theorems.hex_2d.hex_6f.Thm_HermitekLEAN_qkn_real
attribute [local simp] HermitekLEAN.hermiteCoeff_phi0
attribute [local simp] HermitekLEAN.qkn_real



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
noncomputable section
open DimdPolyLEAN
namespace DimdPolyLEAN
theorem _root_.solution
    {d : Nat} (hd : 0 < d) (kappa : MultiIndex d)
    (F G : Pkappa d kappa) :
    evalPkappa kappa (F - G) = fun z => evalPkappa kappa F z - evalPkappa kappa G z := by
  let _ := hd
  have hneg : -G = (-1 : ℂ) • G := by
    simp_all
  rw [sub_eq_add_neg, hneg, evalPkappa_add hd kappa F ((-1 : ℂ) • G),
    evalPkappa_smul hd kappa (-1 : ℂ) G]
  ext z
  simp [sub_eq_add_neg]
end DimdPolyLEAN
