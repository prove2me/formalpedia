-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:57.711485+00:00
-- url     : https://prove2.me/submissions/1f59c824-f6c9-4e32-81dd-e4ae370b796e

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 8 9 = quadraticGateCoefficient 8 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
