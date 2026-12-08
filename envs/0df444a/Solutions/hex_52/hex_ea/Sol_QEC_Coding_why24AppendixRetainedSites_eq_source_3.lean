-- Prove2me | solution 3 for QEC.Coding.why24AppendixRetainedSites_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:53.833459+00:00
-- url     : https://prove2.me/submissions/c92147f8-36d5-4db0-9fd2-22f38bc110eb

import Definitions.hex_84.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Data
import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    why24AppendixRetainedSites = ({0, 1, 2} : Finset (Fin 10)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
