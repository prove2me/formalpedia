-- Prove2me | solution 1 for NielsenSemitaLogic.prop_3_5_timeRank_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:16:32.482388+00:00
-- url     : https://prove2.me/submissions/b0a18e83-eb96-4c98-bfbb-a394a500dc1e

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover

open NielsenSemitaLogic Classical

theorem solution {X : Type} (L : LevinCover X) :
    UniformCollapse L ↔ ∃ K : ℕ, ∀ φ : X, timeRank L φ ≤ K := by
  have nle : ∀ {k j : ℕ}, k ≤ j → L.stage k ⊆ L.stage j := by
    intro k j h
    induction j, h using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact ih.trans (L.nested j)
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, fun φ => Nat.find_min' (L.exhaustive φ) (hK φ)⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun φ => nle (hK φ) (Nat.find_spec (L.exhaustive φ))⟩
