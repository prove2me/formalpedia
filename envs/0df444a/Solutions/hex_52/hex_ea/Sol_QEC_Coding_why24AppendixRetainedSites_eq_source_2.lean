-- Prove2me | solution 2 for QEC.Coding.why24AppendixRetainedSites_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:36.957483+00:00
-- url     : https://prove2.me/submissions/eb110556-11b7-4f50-ad5e-08535ff114ca

import Definitions.hex_84.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Data
import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    why24AppendixRetainedSites = ({0, 1, 2} : Finset (Fin 10)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
