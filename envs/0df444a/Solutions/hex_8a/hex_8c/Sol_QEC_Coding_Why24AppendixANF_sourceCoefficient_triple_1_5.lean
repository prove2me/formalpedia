-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:11:08.359761+00:00
-- url     : https://prove2.me/submissions/4afb80da-f082-48b6-a336-64b1bb74f616

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
import Theorems.hex_2e.hex_64.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5_6
import Theorems.hex_bb.hex_db.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5_7
import Theorems.hex_3f.hex_96.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5_8
import Theorems.hex_0f.hex_ac.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5_9

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (third : Fin 10)
    (hlt : (5 : Fin 10) < third) :
    sourceTripleCoefficient 1 5 third = cubicGateCoefficient 1 5 third := by
  fin_cases third
  · change (5 : Nat) < 0 at hlt
    omega
  · change (5 : Nat) < 1 at hlt
    omega
  · change (5 : Nat) < 2 at hlt
    omega
  · change (5 : Nat) < 3 at hlt
    omega
  · change (5 : Nat) < 4 at hlt
    omega
  · change (5 : Nat) < 5 at hlt
    omega
  · exact sourceCoefficient_triple_1_5_6
  · exact sourceCoefficient_triple_1_5_7
  · exact sourceCoefficient_triple_1_5_8
  · exact sourceCoefficient_triple_1_5_9
end QEC.Coding.Why24AppendixANF
