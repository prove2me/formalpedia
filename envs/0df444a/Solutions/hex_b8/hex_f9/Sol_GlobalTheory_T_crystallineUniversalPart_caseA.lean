-- Prove2me | solution 1 for GlobalTheory.T.crystallineUniversalPart_caseA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:15:31.716058+00:00
-- url     : https://prove2.me/submissions/066fab14-0aee-47cf-9fb1-f5f76c864896

import Mathlib
import Definitions.hex_30.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineUniversalPartCaseA
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineUniversalPartCaseAStatement
import Theorems.hex_f9.hex_41.Thm_GlobalTheory_universalPart_caseA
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
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.AdmUnivA D HW F Cm → DeltaInvariantLattices.P9 D HW F → LiftingTheory.ConclusionH D HW F → TruncatedSeriesCountingBounds.adm15 D → UnusedSlot80.UniversalComponentCaseA D HW F Cm := by
  first | exact @GlobalTheory.universalPart_caseA | exact GlobalTheory.universalPart_caseA | (intros; apply GlobalTheory.universalPart_caseA <;> assumption)
