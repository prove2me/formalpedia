-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:59.367044+00:00
-- url     : https://prove2.me/submissions/1e009a7d-ea19-4313-adc7-3afc84a53ec9

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 4 7 = quadraticGateCoefficient 4 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
