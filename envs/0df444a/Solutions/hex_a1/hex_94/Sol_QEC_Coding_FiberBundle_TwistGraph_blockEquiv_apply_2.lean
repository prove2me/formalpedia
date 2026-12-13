-- Prove2me | solution 2 for QEC.Coding.FiberBundle.TwistGraph.blockEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.512791+00:00
-- url     : https://prove2.me/submissions/22b94f57-ac1d-4f3d-8c9d-5b6c6411fac8

import Mathlib
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.TwistGraph
open scoped BigOperators
theorem solution
    (ell : Nat) [NeZero ell]
    (uk : ZMod ell × Fin ell) :
    blockEquiv ell uk = blockPosition ell uk := by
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
  | (try unfold blockEquiv; try unfold ell; try unfold blockPosition; first | rfl | simp_all | ring | omega | grind | aesop)
