-- Prove2me | solution 3 for H65K.Slab.head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:45.952666+00:00
-- url     : https://prove2.me/submissions/da3e35d8-3808-401f-9b78-035e26651cdc

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.slabHeadOK S = true := by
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
  | (try unfold Arb4.slabHeadOK; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
