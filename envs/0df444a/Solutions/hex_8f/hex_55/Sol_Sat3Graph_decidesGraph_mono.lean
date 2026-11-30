-- Prove2me | solution 1 for Sat3Graph.decidesGraph_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:48:31.548608+00:00
-- url     : https://prove2.me/submissions/ba8842a9-a015-4455-8372-6a6b9632491f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_be.hex_0c.Def_Sat3Graph_Defs
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Mathlib.Tactic
import Definitions.hex_1d.hex_57.Def_Sat3Graph_Host
import Theorems.hex_c3.hex_ad.Thm_Sat3Graph_size_mono
import Theorems.hex_3e.hex_25.Thm_Sat3Graph_time_mono
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono


set_option autoImplicit false
section
section
open Sat3Graph
open Groundwork Groundwork.Prog GraphProblems Paper SplitSat
namespace Sat3Graph
theorem _root_.solution {Ms : StepMachine (List Bool) Bool} {p : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ → Prop} {δ δ' : ℝ} {c c' : ℕ}
    (hδ : δ ≤ δ') (hc : c ≤ c') (h : DecidesGraph Ms p δ c) : DecidesGraph Ms p δ' c' := by
  intro n G s hs
  obtain ⟨T, b, r, hb, hT⟩ := h n G s hs
  exact ⟨T, b, r.mono le_rfl (size_mono hc n), hb, hT.trans (time_mono hδ hc n)⟩
end Sat3Graph
