-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_4_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:45.569817+00:00
-- url     : https://prove2.me/submissions/9af6c055-6bf0-4471-9d32-5ab14c459155

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_0e.hex_dc.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part12
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 3 4 6 = cubicGateCoefficient 3 4 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
