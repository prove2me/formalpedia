-- Prove2me | solution 3 for QEC.Distillation.BK15.l2DualWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:40.97674+00:00
-- url     : https://prove2.me/submissions/cebba375-f6f3-4797-bad3-77bd6b7cf415

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution : l2DualWords.card = 32 := by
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
  | (try unfold l2DualWords.card; first | rfl | omega | ring | norm_num | simp_all | grind)
