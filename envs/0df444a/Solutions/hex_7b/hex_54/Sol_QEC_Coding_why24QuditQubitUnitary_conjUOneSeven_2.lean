-- Prove2me | solution 2 for QEC.Coding.why24QuditQubitUnitary_conjUOneSeven
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:21.151081+00:00
-- url     : https://prove2.me/submissions/11da6304-de0c-4d87-836e-ae9058a9ce7a

import Definitions.hex_23.hex_65.Def_QEC_Coding_QuditQubitConversion_Transport
import Definitions.hex_5e.hex_00.Def_QEC_Coding_QuditQubitConversion_U7Gate
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
open scoped BigOperators
theorem solution :
    why24QuditQubitUnitary.conjOperator why24UOneSeven = why24QubitUOneSeven := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
