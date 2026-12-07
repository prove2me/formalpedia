-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:48.932574+00:00
-- url     : https://prove2.me/submissions/3a1b4b40-603a-40d5-80cd-b4b6fdbb532d

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 5 7 = cubicGateCoefficient 1 5 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
