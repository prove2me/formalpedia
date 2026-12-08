-- Prove2me | solution 3 for ManyPts.smooth_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:27.510798+00:00
-- url     : https://prove2.me/submissions/7ea7220a-ec7d-44b8-80ba-3a540f0cb97a

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [0,9,0,4,0,1] [0,6,0,8] [3,0,3,0,1] 13 = true := by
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
  | (try unfold bezoutOK; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
