-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_5_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:09.313208+00:00
-- url     : https://prove2.me/submissions/f64b5016-6f8d-4504-b1a6-802d66a97b9f

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 2 5 7 = cubicGateCoefficient 2 5 7 := by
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
  | (try unfold sourceTripleCoefficient; try unfold cubicGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
