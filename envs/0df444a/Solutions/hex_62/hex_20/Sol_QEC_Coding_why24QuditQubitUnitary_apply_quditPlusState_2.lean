-- Prove2me | solution 2 for QEC.Coding.why24QuditQubitUnitary_apply_quditPlusState
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:08.617726+00:00
-- url     : https://prove2.me/submissions/17c700a3-de6b-4d52-a421-c90a17d29d7a

import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_13.hex_85.Def_QEC_Coding_QuditQubitConversion_ResourceCircuit
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    why24QuditQubitUnitary why24QuditPlusState = why24QubitPlusState := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
