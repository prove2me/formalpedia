-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:11:03.598005+00:00
-- url     : https://prove2.me/submissions/70124c90-5468-431c-b2c6-7aa93f19c2d3

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
import Theorems.hex_02.hex_4c.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_5
import Theorems.hex_44.hex_0a.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_6
import Theorems.hex_db.hex_c1.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_7
import Theorems.hex_d8.hex_2e.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_8
import Theorems.hex_bf.hex_3b.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_9

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (third : Fin 10)
    (hlt : (4 : Fin 10) < third) :
    sourceTripleCoefficient 1 4 third = cubicGateCoefficient 1 4 third := by
  fin_cases third
  · change (4 : Nat) < 0 at hlt
    omega
  · change (4 : Nat) < 1 at hlt
    omega
  · change (4 : Nat) < 2 at hlt
    omega
  · change (4 : Nat) < 3 at hlt
    omega
  · change (4 : Nat) < 4 at hlt
    omega
  · exact sourceCoefficient_triple_1_4_5
  · exact sourceCoefficient_triple_1_4_6
  · exact sourceCoefficient_triple_1_4_7
  · exact sourceCoefficient_triple_1_4_8
  · exact sourceCoefficient_triple_1_4_9
end QEC.Coding.Why24AppendixANF
