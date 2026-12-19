-- Prove2me | solution 1 for GlobalTheory.TheoremBAdm.admissible_ranks_of_CMDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:22:13.816238+00:00
-- url     : https://prove2.me/submissions/c8f56ee5-12a7-4606-a7b0-530a93ac5bca

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsiStatement
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcrisStatement
import Definitions.hex_03.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCrystallineExtensionCriterionStatement
import Definitions.hex_67.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGenerationUnramifiedStatement
import Definitions.hex_fd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DDeRhamEqDCrisOfUnramifiedStatement
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystallineStatement
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsExactAdm
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrExtensionClassFormula
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedFormsStatement
import Definitions.hex_46.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleArcDatumGivesArcPropertyStatement
import Definitions.hex_7e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcTheoremToolsOfWachModuleConclusionsStatement
import Definitions.hex_65.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachRelayLemmaArcCoordinateHypothesesStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSplittingAlongArcsOfAdmissibleStatement
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineUniversalPartCaseAStatement
import Definitions.hex_25.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBHypothesesAdmitted
import Theorems.hex_a0.hex_78.Thm_Formalism_MainNotions_ArcLiftingSetup_content_divisibility_clause
import Theorems.hex_f6.hex_2b.Thm_GlobalTheory_HerrExtClass_herr_extension_class_formula
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_T_arcCoordinatesCaseA_of_admArcA_of_P1free_of_adm11
import Theorems.hex_0c.hex_64.Thm_GlobalTheory_T_arcTheorem_tools_of_wachModuleConclusions
import Theorems.hex_f8.hex_51.Thm_GlobalTheory_T_blochKato_crystalline_extension_criterion
import Theorems.hex_02.hex_69.Thm_GlobalTheory_T_classSplitting_along_arcs_of_admissible
import Theorems.hex_b8.hex_f9.Thm_GlobalTheory_T_crystallineUniversalPart_caseA
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_T_dDeRham_eq_dCris_of_unramified
import Theorems.hex_54.hex_44.Thm_GlobalTheory_T_dcris_exact_strict_elementwise_crystalline
import Theorems.hex_6b.hex_ce.Thm_GlobalTheory_T_fontaine_fullFaithful_exact_psi
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_T_h1fGeneratorBoundAll_loc
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_T_localConstants_from_admitted_local_Galois_statements
import Theorems.hex_2d.hex_dc.Thm_GlobalTheory_T_ramifiedCoefficientChains_adm11
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_T_wachModuleLocalConclusions_usedForms
import Theorems.hex_e6.hex_d5.Thm_GlobalTheory_T_wachRelayLemma_arcCoordinateHypotheses
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_jumps_exact_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TheoremBAdm
namespace GlobalTheory.TheoremBAdm
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      ArcLiftingSetup.admitted D HW F Cm 10 23 32 32 8 := by
  intro hBK hTD hEC D HW F Cm
  have hN1 := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  obtain ⟨hP1, -, -, -, -, hP6, -, hP8, hP9, -⟩ := hN1
  have h54 := GlobalTheory.T.localConstants_from_admitted_local_Galois_statements hBK hTD hEC D HW F Cm
  obtain ⟨-, ⟨hWX, -⟩, hW1, -, -, hH, -, -⟩ := h54
  have hB := GlobalTheory.T.arcTheorem_tools_of_wachModuleConclusions D HW F Cm
  obtain ⟨hSat, -, hSatP, hPi0, hKL, hKill, -, hF1, -⟩ := hB
  obtain ⟨hRelay, hArcAdm⟩ := GlobalTheory.T.wachRelayLemma_arcCoordinateHypotheses hBK hTD hEC D HW F Cm
  have hA11 := GlobalTheory.T.ramifiedCoefficientChains_adm11 D
  have hArc := GlobalTheory.T.arcCoordinatesCaseA_of_admArcA_of_P1free_of_adm11 D HW F Cm hArcAdm hP1 hA11
  have hJ := (GlobalTheory.jumps_exact_adm D HW F).2
  have hExt := GlobalTheory.HerrExtClass.herr_extension_class_formula D HW F
  have hAdm9 := GlobalTheory.T.dcris_exact_strict_elementwise_crystalline D
  have hSplit := GlobalTheory.T.classSplitting_along_arcs_of_admissible D HW F Cm ⟨hP8, hP9, hW1, hJ, hExt, hF1, hRelay, hArc⟩ hArcAdm hP1 hP6 hWX
    (GlobalTheory.T.fontaine_fullFaithful_exact_psi D HW F) hJ hAdm9 hA11
  have hUniv := GlobalTheory.T.crystallineUniversalPart_caseA D HW F Cm ⟨hSat, hKL, hPi0, hArc⟩ hP9 hH (GlobalTheory.T.dDeRham_eq_dCris_of_unramified D)
  exact ⟨(GlobalTheory.T.wachModuleLocalConclusions_usedForms D HW F Cm).1, GlobalTheory.T.localConstants_from_admitted_local_Galois_statements hBK hTD hEC D HW F Cm, hSat, hSatP, hKill,
    ArcLiftingSetup.content_divisibility_clause D, GlobalTheory.T.h1fGeneratorBoundAll_loc D, hRelay, hArc, hSplit, hUniv, hAdm9, GlobalTheory.T.blochKato_crystalline_extension_criterion D⟩
end GlobalTheory.TheoremBAdm
