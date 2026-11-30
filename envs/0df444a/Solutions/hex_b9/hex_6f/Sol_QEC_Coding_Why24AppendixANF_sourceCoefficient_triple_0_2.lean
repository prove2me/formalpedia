-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:29:12.58823+00:00
-- url     : https://prove2.me/submissions/e3d68314-9296-4ee5-acb8-ad9efe2cc3d0

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
import Theorems.hex_20.hex_77.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_3
import Theorems.hex_04.hex_bf.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_4
import Theorems.hex_44.hex_b7.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_5
import Theorems.hex_cb.hex_61.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_6
import Theorems.hex_74.hex_62.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_7
import Theorems.hex_a9.hex_3d.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_8
import Theorems.hex_6f.hex_5b.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_2_9

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (third : Fin 10)
    (hlt : (2 : Fin 10) < third) :
    sourceTripleCoefficient 0 2 third = cubicGateCoefficient 0 2 third := by
  fin_cases third
  · change (2 : Nat) < 0 at hlt
    omega
  · change (2 : Nat) < 1 at hlt
    omega
  · change (2 : Nat) < 2 at hlt
    omega
  · exact sourceCoefficient_triple_0_2_3
  · exact sourceCoefficient_triple_0_2_4
  · exact sourceCoefficient_triple_0_2_5
  · exact sourceCoefficient_triple_0_2_6
  · exact sourceCoefficient_triple_0_2_7
  · exact sourceCoefficient_triple_0_2_8
  · exact sourceCoefficient_triple_0_2_9
end QEC.Coding.Why24AppendixANF
