-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:26.923869+00:00
-- url     : https://prove2.me/submissions/de09374d-6ecd-41ae-8eda-9f5ae1abb9e1

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 8 9 = cubicGateCoefficient 1 8 9 := by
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
