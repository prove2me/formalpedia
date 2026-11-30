-- Prove2me | solution 1 for GlobalTheory.OldSpace.slash_T_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:00:34.95455+00:00
-- url     : https://prove2.me/submissions/e297b6c3-4a07-42a2-a7f1-3c5f3585af94

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_52.hex_71.Thm_GlobalTheory_OldSpace_toGL_mat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
theorem _root_.solution (N : ℕ) (k : ℤ) (f : CuspForm (CongruenceSubgroup.Gamma1 N) k) (j : ℤ) :
    ⇑f ∣[k] toGL !![1, j; 0, 1] = ⇑f := by
  have hm : ModularGroup.T ^ j ∈ CongruenceSubgroup.Gamma1 N := by
    rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T_zpow]
    simp
  have e : toGL !![1, j; 0, 1] = Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) := by
    rw [← toGL_mat, mat, ModularGroup.coe_T_zpow]
  rw [e]
  exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hm)
end GlobalTheory.OldSpace
