-- Prove2me | solution 3 for QEC.Coding.why24QuditQubitUnitary_conjUOneSeven
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:17.809509+00:00
-- url     : https://prove2.me/submissions/ab65186e-38dc-4a28-8bcf-f188bc2b67a5

import Definitions.hex_23.hex_65.Def_QEC_Coding_QuditQubitConversion_Transport
import Definitions.hex_5e.hex_00.Def_QEC_Coding_QuditQubitConversion_U7Gate
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
open scoped BigOperators
theorem solution :
    why24QuditQubitUnitary.conjOperator why24UOneSeven = why24QubitUOneSeven := by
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
  | (try unfold why24QuditQubitUnitary.conjOperator; try unfold why24UOneSeven; try unfold why24QubitUOneSeven; first | rfl | ring | abel | norm_num | simp_all | grind)
