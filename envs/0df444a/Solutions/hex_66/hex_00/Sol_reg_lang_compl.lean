-- Prove2me | solution 1 for reg_lang_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:47:49.902318+00:00
-- url     : https://prove2.me/submissions/1c2f1bf4-e1fa-47d0-92ad-f75e6a707a5c

import Definitions.hex_ba.hex_ca.Def_AutomataTheory_Automata_Sum
import Definitions.hex_18.hex_2a.Def_AutomataTheory_Automata_Prod
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
import Definitions.hex_9a.hex_e2.Def_AutomataTheory_Automata_Concat
import Definitions.hex_32.hex_7f.Def_AutomataTheory_Automata_Loop
import Definitions.hex_f0.hex_91.Def_AutomataTheory_Automata_Congr
import Definitions.hex_ef.hex_15.Def_AutomataTheory_Languages_RegLang
import Theorems.hex_44.hex_a7.Thm_reg_lang_det_accept
import Theorems.hex_af.hex_23.Thm_Automata_da_acc_lang_compl


set_option autoImplicit true
open Function Set Filter Sum Stream'
open scoped Computability
attribute [local implicit_reducible] Stream'
open Classical
variable {A : Type}
theorem _root_.solution [Inhabited A] {L : Set (List A)}
    (h : RegLang L) : RegLang Lᶜ := by
  obtain ⟨M, acc, h_fin, h_l⟩ := reg_lang_det_accept h
  use M.toNA, accᶜ ; constructor
  · exact h_fin
  · simp +instances [Automata.da_acc_lang_compl, h_l]
