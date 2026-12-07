-- Prove2me | solution 2 for GlobalTheory.EX.DQ.Model.mt_setDiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:12.765052+00:00
-- url     : https://prove2.me/submissions/6cc7add4-c6db-4107-9698-7aecf9f8dd3e

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
theorem solution (D : D7) (N) (h) : MtStableAt (setDiv D N h) ↔ MtStableAt D := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
