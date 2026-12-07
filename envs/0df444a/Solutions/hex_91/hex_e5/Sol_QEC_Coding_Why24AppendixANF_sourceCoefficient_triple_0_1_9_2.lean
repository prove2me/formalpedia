-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:00.884647+00:00
-- url     : https://prove2.me/submissions/43036fa8-a2b6-4777-ae18-7fc15e0fdee2

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 1 9 = cubicGateCoefficient 0 1 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
