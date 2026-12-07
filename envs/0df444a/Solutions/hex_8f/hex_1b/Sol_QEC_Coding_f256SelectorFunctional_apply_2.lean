-- Prove2me | solution 2 for QEC.Coding.f256SelectorFunctional_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:39.498385+00:00
-- url     : https://prove2.me/submissions/f0248ba2-d391-49d4-8de0-eaf2fb31a1e6

import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (v : Fin 512 → ZMod 2) :
    f256SelectorFunctional v = f256RMFEpsi (f256MFEPsi v) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
