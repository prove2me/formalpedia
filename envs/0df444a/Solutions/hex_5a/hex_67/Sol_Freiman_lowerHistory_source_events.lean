-- Prove2me | solution 1 for Freiman.lowerHistory_source_events
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T13:07:02.923681+00:00
-- url     : https://prove2.me/submissions/967461f1-ebb9-4f76-b669-9476061c15fc

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
import Mathlib.Tactic
import Theorems.hex_1d.hex_b0.Thm_Freiman_lowerHistory_reached_base
import Theorems.hex_89.hex_0f.Thm_Freiman_lowerHistory_reached_goodness
import Theorems.hex_7b.hex_72.Thm_Freiman_lowerHistory_reached_choices
import Theorems.hex_31.hex_16.Thm_Freiman_lowerHistory_reached_normalizations
import Theorems.hex_4a.hex_98.Thm_Freiman_lowerHistory_reached_final
import Theorems.hex_bb.hex_45.Thm_Freiman_lowerHistory_goodness_semantics
import Theorems.hex_9f.hex_f8.Thm_Freiman_lowerHistory_pull_value
import Theorems.hex_f2.hex_7f.Thm_Freiman_lowerHistory_source_choices
import Theorems.hex_17.hex_ff.Thm_Freiman_lowerHistory_width_threshold
import Theorems.hex_e4.hex_c1.Thm_Freiman_lower_forced_reflections
import Theorems.hex_4d.hex_1f.Thm_Freiman_lower_entry_family_domain

open Freiman

theorem solution (t : ℝ) (h : ℕ → LowerPair) (n : ℕ) (hh : lowerHistory t h n)
    (base : LowerPair) (p : LowerHistoryPath) (hp : lowerHistoryStructural p) (hr : lowerHistoryReached t h n base p) (haz : lowerHistoryHazard p.row (h n)) :
    LowerHistorySourceEvents base p := by
  exact ⟨lowerHistory_reached_base lower_entry_family_domain lowerHistory_goodness_semantics t h n hh base p hp hr,
    lowerHistory_reached_goodness lowerHistory_goodness_semantics lowerHistory_pull_value t h n hh base p hp hr,
    lowerHistory_reached_choices lowerHistory_source_choices lowerHistory_pull_value t h n hh base p hp hr,
    lowerHistory_reached_normalizations lower_forced_reflections lowerHistory_width_threshold t h n hh base p hp hr,
    lowerHistory_reached_final lowerHistory_pull_value t h n hh base p hp hr haz⟩
