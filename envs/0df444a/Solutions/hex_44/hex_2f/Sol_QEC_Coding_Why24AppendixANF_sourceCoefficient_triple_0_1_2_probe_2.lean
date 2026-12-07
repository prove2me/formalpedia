-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_2_probe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:00.897747+00:00
-- url     : https://prove2.me/submissions/7c82f045-381a-4031-8dbf-d478ab924c42

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 1 2 = cubicGateCoefficient 0 1 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
