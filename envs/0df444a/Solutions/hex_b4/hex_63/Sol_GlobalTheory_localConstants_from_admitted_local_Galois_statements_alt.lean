-- Prove2me | solution 1 for GlobalTheory.localConstants_from_admitted_local_Galois_statements_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:14:48.411464+00:00
-- url     : https://prove2.me/submissions/d20a0153-c8a4-4add-a2e2-603df27d60a0

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremWachModuleLemmaHypothesesAdmittedStatement
import Definitions.hex_65.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatements
import Theorems.hex_db.hex_0a.Thm_Formalism_MainNotions_CrystallineLiftingBounds_frobenius_lifting
import Theorems.hex_c5.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_frobenius_lifting
import Theorems.hex_19.hex_14.Thm_GlobalTheory_T_liftingTheorem_wachModuleLemma_hypotheses_admitted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      LiftingTheory.aux₃ D HW F 10 23 32 32 :=
  fun _ _ _ D HW F Cm => Formalism.MainNotions.LiftingTheory.frobenius_lifting D HW F Cm (GlobalTheory.T.liftingTheorem_wachModuleLemma_hypotheses_admitted D HW F Cm).1
end GlobalTheory
