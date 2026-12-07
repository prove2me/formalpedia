-- Prove2me | solution 2 for QEC.Coding.FiberBundle.card_cycleCells
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:04.549545+00:00
-- url     : https://prove2.me/submissions/d024e331-3f83-4233-9632-b593d82ad3a9

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_9d.hex_63.Def_QEC_Coding_FiberBundle_Core
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
theorem solution (n : Nat) [NeZero n] :
    Fintype.card (ZMod n) = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
