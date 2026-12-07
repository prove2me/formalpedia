-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:00.948898+00:00
-- url     : https://prove2.me/submissions/84cefdc3-b578-44b2-b20f-7eb405125022

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 0 9 = quadraticGateCoefficient 0 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
