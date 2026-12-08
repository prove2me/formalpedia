-- Prove2me | solution 3 for H65K.Count121.chk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:08:14.901763+00:00
-- url     : https://prove2.me/submissions/8bfd887a-c80f-497d-8be8-d185dd822f4a

import Definitions.hex_30.hex_f7.Def_ArdaRH65K_Count121Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q
theorem solution :
    (H11K.validBS (Q.ofNat 121) (Q.ofNat 65000) (Q.frac 65121 2)
      (Q.frac 4209284657 4) 85250 H65K.Count121.E &&
      k6sideB H65K.Count121.G0 H65K.Count121.G1 H65K.Count121.E) = true := by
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
  | (try unfold H11K.validBS; try unfold Q.ofNat; try unfold Q.frac; first | rfl | ring | abel | norm_num | simp_all | grind)
