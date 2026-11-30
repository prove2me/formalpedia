-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_first_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:33:13.076817+00:00
-- url     : https://prove2.me/submissions/50470da4-a13a-4d3c-99c9-4e2589e25e7f

import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
import Definitions.hex_9c.hex_24.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part03
import Definitions.hex_52.hex_37.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part04
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
import Definitions.hex_a9.hex_09.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part06
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
import Definitions.hex_ff.hex_bb.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part11
import Definitions.hex_0e.hex_dc.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part12
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
import Definitions.hex_da.hex_65.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Certificate
import Theorems.hex_b7.hex_35.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_2
import Theorems.hex_97.hex_73.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_3
import Theorems.hex_b1.hex_a4.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4
import Theorems.hex_8a.hex_8c.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5
import Theorems.hex_c1.hex_52.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_6
import Theorems.hex_a4.hex_4e.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_7
import Theorems.hex_99.hex_2a.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_8


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (second third : Fin 10)
    (hfirst : (1 : Fin 10) < second) (hsecond : second < third) :
    sourceTripleCoefficient 1 second third = cubicGateCoefficient 1 second third := by
  fin_cases second
  · change (1 : Nat) < 0 at hfirst
    omega
  · change (1 : Nat) < 1 at hfirst
    omega
  · exact sourceCoefficient_triple_1_2 third hsecond
  · exact sourceCoefficient_triple_1_3 third hsecond
  · exact sourceCoefficient_triple_1_4 third hsecond
  · exact sourceCoefficient_triple_1_5 third hsecond
  · exact sourceCoefficient_triple_1_6 third hsecond
  · exact sourceCoefficient_triple_1_7 third hsecond
  · exact sourceCoefficient_triple_1_8 third hsecond
  · change (9 : Nat) < third.val at hsecond
    omega
end QEC.Coding.Why24AppendixANF
