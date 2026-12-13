-- Prove2me | solution 1 for Yao2026CycleCounts.remainder_exponent_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:17:15.904057+00:00
-- url     : https://prove2.me/submissions/de42a41f-05c3-45fb-96aa-b48f6ab2cc00

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution {β : ℝ} (hβ : 0 < β) {k s : ℕ} (hkβ : 1 < k * β)
    (hs : 2 ≤ s) (hsk : s + 2 ≤ k) :
    max (1 - s * β) 0 + max (1 - ((k : ℝ) - s) * β) 0 < 1 := by
  have h1 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (s:ℝ) + 2 ≤ k := by exact_mod_cast hsk
  have hk : (k:ℝ) * β = s * β + ((k:ℝ) - s) * β := by ring
  rcases max_cases (1 - s * β) 0 with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases max_cases (1 - ((k : ℝ) - s) * β) 0 with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] <;>
    nlinarith


