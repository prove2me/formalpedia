-- Prove2me | solution 1 for GlobalTheory.T.base_change_partitions_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:54.292511+00:00
-- url     : https://prove2.me/submissions/b5c77758-99eb-43e0-ac04-d0c8791876e7

import Mathlib
import Definitions.hex_d7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPerm
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPermStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_f5.hex_5b.Thm_GlobalTheory_BCAllPlaces_main
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_BCGal_main
import Theorems.hex_91.hex_5c.Thm_GlobalTheory_BCPerm_main
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → ∀ (i : D.nd.Loc) (x : D.nd.X i) (P0 PI : D.naut.AV i) (Pa0 Pa : List (Part D.naut.CG)), D.naut.ptV i P0 = some x → D.naut.ptV i PI = some x → IsBCV D.nd D.naut i P0 Pa0 → IsBCV D.nd D.naut i PI Pa → Pa0.Perm Pa := by
  first | exact @GlobalTheory.BCPerm.main | exact GlobalTheory.BCPerm.main | (intros; apply GlobalTheory.BCPerm.main <;> assumption)
end _root_.GlobalTheory.T
