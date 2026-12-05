-- Prove2me | solution 1 for GlobalTheory.T.crysOnCond_of_every_datum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:19:48.202262+00:00
-- url     : https://prove2.me/submissions/9c288a6f-a871-43f0-a186-af9e6c034144

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatum
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatumStatement
import Theorems.hex_3d.hex_25.Thm_GlobalTheory_crysOnCond_all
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
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), CrysOnCond D HW F := by
  first | exact @GlobalTheory.crysOnCond_all | exact GlobalTheory.crysOnCond_all | (intros; apply GlobalTheory.crysOnCond_all <;> assumption)
