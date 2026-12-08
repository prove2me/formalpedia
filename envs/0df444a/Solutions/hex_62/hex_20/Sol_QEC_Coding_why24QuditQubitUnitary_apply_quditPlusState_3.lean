-- Prove2me | solution 3 for QEC.Coding.why24QuditQubitUnitary_apply_quditPlusState
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:12.674846+00:00
-- url     : https://prove2.me/submissions/c8f08568-7f89-474d-9617-07975a58beeb

import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_13.hex_85.Def_QEC_Coding_QuditQubitConversion_ResourceCircuit
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    why24QuditQubitUnitary why24QuditPlusState = why24QubitPlusState := by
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
  | (try unfold why24QuditQubitUnitary; try unfold why24QuditPlusState; try unfold why24QubitPlusState; first | rfl | ring | abel | norm_num | simp_all | grind)
