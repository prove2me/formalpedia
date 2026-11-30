-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:38:44.91282+00:00
-- url     : https://prove2.me/submissions/22b7cc1e-30c9-4939-9d5d-1f6bffa99e91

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
import Theorems.hex_5d.hex_5d.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_0
import Theorems.hex_8b.hex_d5.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_1
import Theorems.hex_0f.hex_68.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_2
import Theorems.hex_77.hex_64.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_3
import Theorems.hex_11.hex_a8.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_4
import Theorems.hex_b1.hex_2b.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_5
import Theorems.hex_c6.hex_06.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_6
import Theorems.hex_69.hex_d0.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_7

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (first second third : Fin 10)
    (hfirst : first < second) (hsecond : second < third) :
    sourceTripleCoefficient first second third =
      cubicGateCoefficient first second third := by
  fin_cases first
  · exact sourceCoefficient_triple_first_0 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_1 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_2 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_3 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_4 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_5 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_6 second third hfirst hsecond
  · exact sourceCoefficient_triple_first_7 second third hfirst hsecond
  · change (8 : Nat) < second.val at hfirst
    change second.val < third.val at hsecond
    omega
  · change (9 : Nat) < second.val at hfirst
    change second.val < third.val at hsecond
    omega
end QEC.Coding.Why24AppendixANF
