-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_4_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:37.936759+00:00
-- url     : https://prove2.me/submissions/59e5a364-dab8-45a2-91e4-5259071e1969

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 2 4 8 = cubicGateCoefficient 2 4 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
