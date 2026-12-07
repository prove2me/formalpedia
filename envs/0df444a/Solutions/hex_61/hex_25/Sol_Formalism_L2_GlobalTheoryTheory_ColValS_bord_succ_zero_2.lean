-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:44.05298+00:00
-- url     : https://prove2.me/submissions/d5f90482-5686-4049-9e1f-98fc4c20cd0d

import Mathlib
import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Matrix
variable {O : Type} [CommRing O]
theorem solution {m : ℕ} (M : Matrix (Fin m) (Fin m) O) (i : Fin m) :
    bord M i.succ 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
