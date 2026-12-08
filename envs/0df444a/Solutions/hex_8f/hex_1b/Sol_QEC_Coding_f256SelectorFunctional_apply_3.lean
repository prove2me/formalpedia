-- Prove2me | solution 3 for QEC.Coding.f256SelectorFunctional_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:21.636248+00:00
-- url     : https://prove2.me/submissions/777b562f-0b42-4eaa-8297-7f976d724b28

import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (v : Fin 512 → ZMod 2) :
    f256SelectorFunctional v = f256RMFEpsi (f256MFEPsi v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold f256SelectorFunctional; try unfold f256RMFEpsi; try unfold f256MFEPsi; first | rfl | simp_all | ring | omega | grind | aesop)
