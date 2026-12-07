-- Prove2me | solution 2 for Formalism.UG.P.cT_conj_eq_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:49.523237+00:00
-- url     : https://prove2.me/submissions/c3b1f4ac-bd56-4fec-b51c-9557f98f8e22

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution (M : Matrix n n ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = star M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
