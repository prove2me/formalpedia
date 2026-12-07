-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_3_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:47.768625+00:00
-- url     : https://prove2.me/submissions/02b47858-b8cf-4cec-b345-a55802cc4051

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 2 3 9 = cubicGateCoefficient 2 3 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
