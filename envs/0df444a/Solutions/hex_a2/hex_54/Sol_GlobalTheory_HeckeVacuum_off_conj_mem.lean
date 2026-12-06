-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.off_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:40.279101+00:00
-- url     : https://prove2.me/submissions/7bd8f78c-5e6b-4836-9704-90228255981c

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_9b.hex_69.Thm_GlobalTheory_HeckeVacuum_smul_actO_mem
import Theorems.hex_67.hex_8b.Thm_GlobalTheory_HeckeVacuum_act_mul
import Theorems.hex_4e.hex_a7.Thm_GlobalTheory_HeckeVacuum_act_one
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_a2.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_one
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_RatAut_act_mul
import Theorems.hex_65.hex_10.Thm_GlobalTheory_RatAut_act_one
import Theorems.hex_97.hex_be.Thm_GlobalTheory_SplitHecke_suppAt_one
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_2c.hex_cc.Thm_GlobalTheory_SplitScalar_off_smul_actO
import Theorems.hex_59.hex_70.Thm_GlobalTheory_WeilUniq_suppAt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
variable {LS : Set (Fin S.rank → D.host.E)} {e : AE D} {ϖ : D.host.E} {k : ℕ} {α : GA D T}
namespace GlobalTheory.HeckeVacuum
theorem _root_.solution (he : IsSplitIdem D e) (hα : IsHeckeElt T e ϖ k α) (w : WO S T)
    (hw : actO S T 1 α⁻¹ w ∈ latO S T LS (L0c D T) fun _ => True) :
    w - cA D e • w ∈ latO S T LS (L0c D T) fun _ => True := by
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ latO S T LS (L0c D T) fun _ => True, w = actO S T 1 α u :=
    ⟨_, hw, by rw [← act_mul, mul_inv_cancel, act_one]⟩
  have h1 := smul_actO_mem LS (L0c D T) e α hα.2.2.1 u hu
  have h2 := GlobalTheory.SplitScalar.off_smul_actO (GlobalTheory.SplitLinear.suppAt_one e S) hα.2.1 u
  have h3 : actO S T 1 α u - cA D e • actO S T 1 α u =
      (1 - (e + cA D e)) • actO S T 1 α u + e • actO S T 1 α u := by
    rw [← add_smul, show 1 - (e + cA D e) + e = 1 - cA D e by ring, sub_smul, one_smul]
  rw [h3, h2, sub_smul, add_smul, one_smul]
  exact add_mem (sub_mem hu (add_mem (GlobalTheory.SplitScalar.idem_smul_mem he.1 u hu)
    (GlobalTheory.SplitScalar.idem_smul_mem he'.1 u hu))) h1
end GlobalTheory.HeckeVacuum
