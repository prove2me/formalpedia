-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:53.636619+00:00
-- url     : https://prove2.me/submissions/506a7a87-bde0-4d22-acd4-c9bcc9421bd4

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
theorem solution {m : ℕ} (M : Matrix (Fin m) (Fin m) O) (i j : Fin m) :
    bord M i.succ j.succ = M i j := by 
  rfl
