-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:12:45.733182+00:00
-- url     : https://prove2.me/submissions/fe2c0d31-4278-4947-872a-18bbb66b92fc

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
import Theorems.hex_53.hex_89.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_7_8
import Theorems.hex_fa.hex_63.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_7_9

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (third : Fin 10)
    (hlt : (7 : Fin 10) < third) :
    sourceTripleCoefficient 3 7 third = cubicGateCoefficient 3 7 third := by
  fin_cases third
  · change (7 : Nat) < 0 at hlt
    omega
  · change (7 : Nat) < 1 at hlt
    omega
  · change (7 : Nat) < 2 at hlt
    omega
  · change (7 : Nat) < 3 at hlt
    omega
  · change (7 : Nat) < 4 at hlt
    omega
  · change (7 : Nat) < 5 at hlt
    omega
  · change (7 : Nat) < 6 at hlt
    omega
  · change (7 : Nat) < 7 at hlt
    omega
  · exact sourceCoefficient_triple_3_7_8
  · exact sourceCoefficient_triple_3_7_9
end QEC.Coding.Why24AppendixANF
