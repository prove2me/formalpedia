-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_1_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:00.773174+00:00
-- url     : https://prove2.me/submissions/390d1b17-8c12-4845-8b8e-a70c6f280eed

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 1 5 = quadraticGateCoefficient 1 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
