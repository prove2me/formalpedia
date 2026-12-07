-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:52.592654+00:00
-- url     : https://prove2.me/submissions/16bc8610-3d98-4d51-aa66-8a0e7e9b2f67

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 2 8 = cubicGateCoefficient 1 2 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
