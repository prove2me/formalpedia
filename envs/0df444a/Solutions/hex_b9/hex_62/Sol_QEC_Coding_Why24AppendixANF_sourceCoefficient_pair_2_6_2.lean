-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:59.336904+00:00
-- url     : https://prove2.me/submissions/05999e92-6904-48c1-9625-85da59033320

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 2 6 = quadraticGateCoefficient 2 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
