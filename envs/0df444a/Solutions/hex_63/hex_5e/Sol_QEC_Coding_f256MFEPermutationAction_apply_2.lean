-- Prove2me | solution 2 for QEC.Coding.f256MFEPermutationAction_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:58.042495+00:00
-- url     : https://prove2.me/submissions/000e3669-e0ee-4006-9570-8e16772d5299

import Definitions.hex_fe.hex_f4.Def_QEC_Coding_FiniteFieldMultiplication_SelfDualBasis
import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (pi : Equiv.Perm (Fin 512))
    (v : Fin 512 → ZMod 2) (q : Fin 512) :
    f256MFEPermutationAction pi v q = v (pi q) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
