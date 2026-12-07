-- Prove2me | solution 2 for Automata.det_muller_accept_compl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:53.535776+00:00
-- url     : https://prove2.me/submissions/399515d4-9297-47ac-a872-daea3abc17dc

import Definitions.hex_cc.hex_37.Def_AutomataTheory_Automata_Basic
import Definitions.hex_75.hex_fa.Def_AutomataTheory_Languages_Basic
import Definitions.hex_a2.hex_14.Def_AutomataTheory_Sequences_InfOcc
import Definitions.hex_d1.hex_a3.Def_AutomataTheory_Automata_Det
set_option autoImplicit true
open Function Set Filter Stream'
attribute [local instance_reducible] Stream'
open Automata
variable {A : Type}
theorem solution (M : DA A) (accSet : Set (Set M.State)) (as : Stream' A) :
    M.MullerAccept accSetᶜ as ↔ ¬ M.MullerAccept accSet as := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
