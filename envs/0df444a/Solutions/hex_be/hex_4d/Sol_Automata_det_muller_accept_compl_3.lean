-- Prove2me | solution 3 for Automata.det_muller_accept_compl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:13.832243+00:00
-- url     : https://prove2.me/submissions/51639aec-ab7a-45f7-a9ca-91717e878c46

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold M.MullerAccept; try unfold accSet; first | tauto | simp_all | grind | aesop)
