-- Prove2me | solution 2 for GlobalTheory.PSer.PwLaws.pw_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:23.419472+00:00
-- url     : https://prove2.me/submissions/7f2f2866-b6ad-4c5e-b69b-55a050e844a7

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.PwLaws
variable {l : ℕ} [Fact l.Prime]
theorem solution (x : Fl l) : pw 0 x = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
