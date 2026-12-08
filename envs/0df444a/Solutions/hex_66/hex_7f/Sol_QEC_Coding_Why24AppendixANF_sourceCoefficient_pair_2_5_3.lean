-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:31.991242+00:00
-- url     : https://prove2.me/submissions/fda66c61-04d5-4f75-af89-6f8400f1dcfe

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 2 5 = quadraticGateCoefficient 2 5 := by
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
  | (try unfold sourcePairCoefficient; try unfold quadraticGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
