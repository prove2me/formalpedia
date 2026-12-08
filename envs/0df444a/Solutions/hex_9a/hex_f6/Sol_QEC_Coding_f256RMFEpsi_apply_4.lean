-- Prove2me | solution 4 for QEC.Coding.f256RMFEpsi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:21.648485+00:00
-- url     : https://prove2.me/submissions/0727a273-3ef3-495a-9766-9ccffafc5dc4

import Definitions.hex_fe.hex_f4.Def_QEC_Coding_FiniteFieldMultiplication_SelfDualBasis
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (x : F256) :
    f256RMFEpsi x = Algebra.trace (ZMod 2) F256 (f256Alpha ^ 3 * x) := by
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
  | (try unfold f256RMFEpsi; try unfold Algebra.trace; try unfold ZMod; first | rfl | simp_all | ring | omega | grind | aesop)
