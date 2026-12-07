-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_4_5_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:44.015116+00:00
-- url     : https://prove2.me/submissions/0819df81-d060-4781-ba17-d629002a5eea

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 4 5 6 = cubicGateCoefficient 4 5 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
