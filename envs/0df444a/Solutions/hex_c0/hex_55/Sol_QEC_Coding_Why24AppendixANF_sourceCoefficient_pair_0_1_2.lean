-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:01.01173+00:00
-- url     : https://prove2.me/submissions/ddb9f96b-a09e-492f-8656-b05358b800db

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 0 1 = quadraticGateCoefficient 0 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
