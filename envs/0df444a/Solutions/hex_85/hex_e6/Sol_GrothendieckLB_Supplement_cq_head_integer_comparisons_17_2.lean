-- Prove2me | solution 2 for GrothendieckLB.Supplement.cq_head_integer_comparisons_17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:10:23.365929+00:00
-- url     : https://prove2.me/submissions/75492b34-800d-4af2-9c14-a94622b6c153

import Mathlib
import Definitions.hex_b7.hex_c9.Def_GrothendieckLB_Supplement_cqNonlinearHeadCheck
open GrothendieckLB.Supplement
set_option maxRecDepth 50000
theorem solution : CQHeadArithmetic.verifyList 17 (List.range 8) = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
