-- Prove2me | solution 3 for QEC.Coding.f256RMFEpsi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:48.61542+00:00
-- url     : https://prove2.me/submissions/ebcd7ca5-f808-4639-979f-9f411fcf7ae9

import Definitions.hex_fe.hex_f4.Def_QEC_Coding_FiniteFieldMultiplication_SelfDualBasis
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (x : F256) :
    f256RMFEpsi x = Algebra.trace (ZMod 2) F256 (f256Alpha ^ 3 * x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
