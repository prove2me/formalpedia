-- Prove2me | solution 1 for GlobalTheory.T.localLifting_theoremC_hypotheses_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:21:16.530923+00:00
-- url     : https://prove2.me/submissions/faabb0f5-5ad0-4643-8a15-b9d87ca354ce

import Mathlib
import Definitions.hex_49.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremCHypothesesAdmitted
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremCHypothesesAdmittedStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_11.hex_f2.Thm_GlobalTheory_TheoremCAdm_admissible_ranks_of_CMDatum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), RamifiedCoefficientChains.admitted D HW F Cm 10 23 32 32 := by
  first | exact @GlobalTheory.TheoremCAdm.admissible_ranks_of_CMDatum | exact GlobalTheory.TheoremCAdm.admissible_ranks_of_CMDatum | (intros; apply GlobalTheory.TheoremCAdm.admissible_ranks_of_CMDatum <;> assumption)
end _root_.GlobalTheory.T
