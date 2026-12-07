-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_7_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:57.669797+00:00
-- url     : https://prove2.me/submissions/0c4af06e-ec4e-48cd-beb8-da1f26e9d034

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 7 9 = quadraticGateCoefficient 7 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
