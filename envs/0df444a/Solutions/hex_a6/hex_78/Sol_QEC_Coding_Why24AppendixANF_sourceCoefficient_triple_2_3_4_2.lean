-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:48.231171+00:00
-- url     : https://prove2.me/submissions/1fafa348-a619-44a7-b146-e0a539a7faf9

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 2 3 4 = cubicGateCoefficient 2 3 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
