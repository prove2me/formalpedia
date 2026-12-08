-- Prove2me | solution 3 for QEC.Coding.FiberBundle.card_cycleCells
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:36.212466+00:00
-- url     : https://prove2.me/submissions/0e814372-df8a-463d-bf83-a9018f671ee7

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_9d.hex_63.Def_QEC_Coding_FiberBundle_Core
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
theorem solution (n : Nat) [NeZero n] :
    Fintype.card (ZMod n) = n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold ZMod; first | rfl | omega | ring | norm_num | simp_all | grind)
