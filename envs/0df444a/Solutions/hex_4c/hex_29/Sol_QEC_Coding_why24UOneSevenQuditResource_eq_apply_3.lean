-- Prove2me | solution 3 for QEC.Coding.why24UOneSevenQuditResource_eq_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:05.735053+00:00
-- url     : https://prove2.me/submissions/4b833171-758f-43ab-b997-a06c4d1a43dc

import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_13.hex_85.Def_QEC_Coding_QuditQubitConversion_ResourceCircuit
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    why24UOneSevenQuditResource = why24UOneSeven why24QuditPlusState := by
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
  | (try unfold why24UOneSevenQuditResource; try unfold why24UOneSeven; try unfold why24QuditPlusState; first | rfl | simp_all | ring | omega | grind | aesop)
