-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_first_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:33:14.600228+00:00
-- url     : https://prove2.me/submissions/e53e2844-ae57-4074-ad6b-ff2fbff3e1b2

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
import Theorems.hex_57.hex_ca.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_4
import Theorems.hex_b0.hex_05.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_5
import Theorems.hex_bc.hex_b7.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_6
import Theorems.hex_a2.hex_53.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_7
import Theorems.hex_21.hex_03.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_8


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (second third : Fin 10)
    (hfirst : (3 : Fin 10) < second) (hsecond : second < third) :
    sourceTripleCoefficient 3 second third = cubicGateCoefficient 3 second third := by
  fin_cases second
  · change (3 : Nat) < 0 at hfirst
    omega
  · change (3 : Nat) < 1 at hfirst
    omega
  · change (3 : Nat) < 2 at hfirst
    omega
  · change (3 : Nat) < 3 at hfirst
    omega
  · exact sourceCoefficient_triple_3_4 third hsecond
  · exact sourceCoefficient_triple_3_5 third hsecond
  · exact sourceCoefficient_triple_3_6 third hsecond
  · exact sourceCoefficient_triple_3_7 third hsecond
  · exact sourceCoefficient_triple_3_8 third hsecond
  · change (9 : Nat) < third.val at hsecond
    omega
end QEC.Coding.Why24AppendixANF
