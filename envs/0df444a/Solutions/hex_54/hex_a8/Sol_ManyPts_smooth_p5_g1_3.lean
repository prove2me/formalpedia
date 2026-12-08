-- Prove2me | solution 3 for ManyPts.smooth_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:47.497778+00:00
-- url     : https://prove2.me/submissions/5e840391-a1c6-4f41-aeb9-e7aba2e41af2

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [0,3,0,1] [0,2] [2,0,1] 5 = true := by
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
