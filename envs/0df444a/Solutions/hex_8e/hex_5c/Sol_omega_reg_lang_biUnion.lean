-- Prove2me | solution 1 for omega_reg_lang_biUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:51:16.092808+00:00
-- url     : https://prove2.me/submissions/287f69b6-6515-4c3f-b9fd-9f61bf36ff6c

import Definitions.hex_9d.hex_14.Def_AutomataTheory_Automata_OI2
import Definitions.hex_2d.hex_1a.Def_AutomataTheory_Congruences_BuchiCongr
import Definitions.hex_9a.hex_82.Def_AutomataTheory_Languages_ChouekaLemma
import Definitions.hex_4c.hex_90.Def_AutomataTheory_Languages_OmegaRegLang
import Theorems.hex_5e.hex_19.Thm_omega_reg_lang_empty
import Theorems.hex_7e.hex_68.Thm_omega_reg_lang_union

set_option autoImplicit true
open Function Set Filter Sum Stream'
open scoped Computability
attribute [local implicit_reducible] Stream' Set.ncard
attribute [local instance_reducible] Automata.NA.OI2 Automata.NA.addHist Automata.NA.Prod
open Classical
variable {A : Type}
theorem _root_.solution {I : Type} [Finite I] {s : Set I} {L : I → Set (Stream' A)}
    (h : ∀ i ∈ s, OmegaRegLang (L i)) : OmegaRegLang (⋃ i ∈ s, L i) := by
  generalize h_n : s.ncard = n
  induction' n with n h_ind generalizing s
  . obtain ⟨rfl⟩ := (ncard_eq_zero (s := s)).mp h_n
    simp +instances [omega_reg_lang_empty]
  obtain ⟨i, t, h_i, rfl, rfl⟩ := (ncard_eq_succ (s := s)).mp h_n
  simp +instances ; apply omega_reg_lang_union <;> grind
