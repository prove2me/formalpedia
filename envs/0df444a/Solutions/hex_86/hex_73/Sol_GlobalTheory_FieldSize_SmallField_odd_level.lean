-- Prove2me | solution 1 for GlobalTheory.FieldSize.SmallField.odd_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:55.87682+00:00
-- url     : https://prove2.me/submissions/db034480-4f21-407d-a48c-3da13b6f65e4

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayFieldStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.SmallField
namespace GlobalTheory.FieldSize.SmallField
theorem _root_.solution (P : Pre) {p : ℕ} (hp : p ∈ P.host.levelPrimes) :
    Odd (P.host.g 0 * P.host.g 1 * p) ∧ 3 ≤ P.host.g 0 * P.host.g 1 * p := by
  have ho : ∀ q ∈ P.host.levelPrimes, Odd q := fun q hq => by
    have := P.level_mod_four q hq
    rw [Nat.odd_iff]; omega
  refine ⟨((ho _ (P.host.g_level 0)).mul (ho _ (P.host.g_level 1))).mul (ho p hp), ?_⟩
  have h2 := (P.level_prime p hp).two_le
  have h4 := P.level_mod_four p hp
  have h0 : 0 < P.host.g 0 * P.host.g 1 := Nat.mul_pos (P.host.g_prime 0).pos (P.host.g_prime 1).pos
  calc 3 ≤ p := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left p h0
end GlobalTheory.FieldSize.SmallField
