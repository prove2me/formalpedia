-- Prove2me | solution 1 for Eight.card_tests_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:04:31.042409+00:00
-- url     : https://prove2.me/submissions/c51c67af-ca5f-4345-91a2-3e2fb36544d7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3c.hex_0a.Def_Eight_SecProof_NetworkDefs
import Definitions.hex_55.hex_ce.Def_SingleBitPieces_SecProof_Cost
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Mathlib.Tactic
import Definitions.hex_e3.hex_df.Def_Eight_SecProof_Network
import Theorems.hex_f0.hex_5f.Thm_Eight_mem_occurring
import Theorems.hex_fa.hex_b2.Thm_Eight_mem_occurrencesOf
import Theorems.hex_86.hex_db.Thm_Eight_card_occurrences_le
import Theorems.hex_43.hex_ef.Thm_Eight_card_tests_add
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_f3.hex_b0.Thm_Groundwork_SatNet_lit_mem
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Eight
open Finset Groundwork Groundwork.Prog Groundwork.SatNet Paper
namespace Eight
theorem _root_.solution {g : ℕ} (hg : 0 < g) {Φ : Formula} (h3 : ∀ C ∈ Φ, C.length ≤ 3) (hm : 1 ≤ Φ.length) : #(tests g Φ) ≤ 3 * Φ.length - 1 := by
  have h1 := card_tests_add hg h3
  have h2 := card_occurrences_le g Φ
  have h4 : 0 < #(occurrences g Φ) → 0 < #(occurring Φ) := by
    intro h
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (mem_occurrencesOf.1 hp)
    obtain ⟨C, hC, hlC⟩ := lit_mem hl
    exact Finset.card_pos.2 ⟨l.1, mem_occurring.2 ⟨C, hC, l, hlC, rfl⟩⟩
  omega
end Eight
