-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_3_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:58.856566+00:00
-- url     : https://prove2.me/submissions/394bbff8-6190-449d-9d56-586864cfcd8b

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 3 5 = quadraticGateCoefficient 3 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
