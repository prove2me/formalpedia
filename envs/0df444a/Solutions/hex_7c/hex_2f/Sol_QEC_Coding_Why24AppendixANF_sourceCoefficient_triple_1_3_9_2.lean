-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_3_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:50.040806+00:00
-- url     : https://prove2.me/submissions/52bc87e0-899e-4771-b5fa-0584a2d80410

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_a9.hex_09.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part06
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 3 9 = cubicGateCoefficient 1 3 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
