-- Prove2me | solution 1 for GlobalTheory.AdmThmE.admitted_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:18:31.165982+00:00
-- url     : https://prove2.me/submissions/10a108ce-bdb3-45cf-bd1a-40e960a8ae79

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedFormsStatement
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_7e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcTheoremToolsOfWachModuleConclusionsStatement
import Definitions.hex_67.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGenerationUnramifiedStatement
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_43.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeCrystallineSequences
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
import Definitions.hex_40.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremEHypothesesAdmitted
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_00.hex_47.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_main
import Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main
import Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_eb.hex_10.Thm_Formalism_MainNotions_UnusedSlot35_extension_clause
import Theorems.hex_56.hex_a2.Thm_Formalism_MainNotions_UnusedSlot35_extension_invariant_clause
import Theorems.hex_c2.hex_07.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_b9.hex_9b.Thm_GlobalTheory_Cyc_FontW_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main
import Theorems.hex_60.hex_68.Thm_GlobalTheory_Cyc_UnitGen_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_ExpansionsOdd_main
import Theorems.hex_bf.hex_f5.Thm_GlobalTheory_HWL_Cmp_PerMap_main
import Theorems.hex_8f.hex_c3.Thm_GlobalTheory_HWL_IoComm_main
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_da.hex_84.Thm_GlobalTheory_HerrExtUnit_main
import Theorems.hex_90.hex_51.Thm_GlobalTheory_HlCoc_main
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_HodgeCrysSeq_hodge_crystalline_sequences
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_LevelClauseOdd_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_03.hex_88.Thm_GlobalTheory_NL_CocycleInj_main
import Theorems.hex_22.hex_db.Thm_GlobalTheory_NL_DenomStep_main
import Theorems.hex_d1.hex_78.Thm_GlobalTheory_NL_ExtClassKs_main
import Theorems.hex_59.hex_25.Thm_GlobalTheory_NL_FrobDenom_main
import Theorems.hex_cd.hex_cf.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_main
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_NL_IntComplex_main
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_NL_InvX_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_NL_NygaardExtension_main
import Theorems.hex_f9.hex_df.Thm_GlobalTheory_NL_PhiFlat_main
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_NL_PhiSpanKer_main
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_NL_PoleCrys_main
import Theorems.hex_cb.hex_73.Thm_GlobalTheory_NL_SandJumps_main
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_NL_TransitionThirdCase_main
import Theorems.hex_c5.hex_f3.Thm_GlobalTheory_NL_XNTransfer_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_b5.hex_84.Thm_GlobalTheory_PowerScalarMembership_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_0c.hex_64.Thm_GlobalTheory_T_arcTheorem_tools_of_wachModuleConclusions
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_T_h1fGeneratorBoundAll_loc
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_T_localConstants_from_admitted_local_Galois_statements
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_T_wachModuleLocalConclusions_usedForms
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_WeakClosed_SmallW_main
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_WeakClosed_TiltUnif_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.AdmThmE
namespace GlobalTheory.AdmThmE
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), WachCoordinates.admitted D HW F Cm 10 := by
  intro hBK hTD hEC D HW F Cm
  obtain ⟨hU, hE⟩ := GlobalTheory.T.wachModuleLocalConclusions_usedForms D HW F Cm
  obtain ⟨pL, pW, _, _, pWR, pH, pTr, _⟩ := GlobalTheory.T.localConstants_from_admitted_local_Galois_statements hBK hTD hEC D HW F Cm
  obtain ⟨_, hSatE, _, _, _, _, hKillE, _, hF1E, _, hF2E, hTools, hBC⟩ := GlobalTheory.T.arcTheorem_tools_of_wachModuleConclusions D HW F Cm
  obtain ⟨p1, _, _, _, _, _, _, p8, p9, _, _, a, _⟩ := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  have hX := GlobalTheory.HerrExtUnit.main D HW F
  exact ⟨hU, pL, pW, pWR, pH, pTr, hTools, hSatE, hF1E, hF2E, hKillE, GlobalTheory.T.h1fGeneratorBoundAll_loc D, hBC,
    GlobalTheory.HodgeCrysSeq.hodge_crystalline_sequences D, hE,
    Formalism.MainNotions.UnusedSlot35.extension_clause D HW F ⟨p1, p8, hX⟩,
    Formalism.MainNotions.UnusedSlot35.extension_invariant_clause D HW F ⟨p1, p8, p9, a, hX⟩⟩
end GlobalTheory.AdmThmE
