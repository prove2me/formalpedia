-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:28.716276+00:00
-- url     : https://prove2.me/submissions/c1f08adb-8c27-47c9-ae17-d80923e1f036

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 1 3 = cubicGateCoefficient 0 1 3 := by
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
