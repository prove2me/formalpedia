-- Prove2me | solution 3 for H65K.Edge.restTailLo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:46.621997+00:00
-- url     : https://prove2.me/submissions/7a4c9b79-1c7c-4500-b882-e703d1d0fa9a

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    finalLoOK ((E.pc (E.m - 1)).kk - (E.pc 0).kk) E.qhi0 E.qlo1 E.Lo = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold finalLoOK; try unfold E.pc; try unfold E.m; first | rfl | ring | abel | norm_num | simp_all | grind)
