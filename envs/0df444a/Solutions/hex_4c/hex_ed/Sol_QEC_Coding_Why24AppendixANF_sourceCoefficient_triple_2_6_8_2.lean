-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_6_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:37.835042+00:00
-- url     : https://prove2.me/submissions/76314e16-0cc0-43f3-b31c-fbae9463d7e8

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ff.hex_bb.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part11
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 2 6 8 = cubicGateCoefficient 2 6 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
