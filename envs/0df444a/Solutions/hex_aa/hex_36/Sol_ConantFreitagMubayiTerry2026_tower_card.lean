-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.tower_card
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:08.742543+00:00
-- url     : https://prove2.me/submissions/1e922740-e0cb-45f6-b944-89e2fcbf5d2e

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem tower_card' (c : ℕ → ℕ) (h0 : c 0 = 2) (hs : ∀ i, c (i + 1) = c i ^ 3) (n t : ℕ)
    (ht : 1 ≤ t) : c (t - 1) ^ (3 ^ n) = 2 ^ (3 ^ (n + t - 1)) := by
  have hc : ∀ i, c i = 2 ^ (3 ^ i) := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih => rw [hs, ih, ← pow_mul, pow_succ]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [hc, ← pow_mul, ← pow_add]
  congr 2
  omega

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution (c : ℕ → ℕ) (h0 : c 0 = 2) (hs : ∀ i, c (i + 1) = c i ^ 3) (n t : ℕ)
    (ht : 1 ≤ t) : c (t - 1) ^ (3 ^ n) = 2 ^ (3 ^ (n + t - 1)) :=
  tower_card' c h0 hs n t ht
