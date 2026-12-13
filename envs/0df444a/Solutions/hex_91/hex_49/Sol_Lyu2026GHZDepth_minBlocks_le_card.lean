-- Prove2me | solution 1 for Lyu2026GHZDepth.minBlocks_le_card
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:21:16.674003+00:00
-- url     : https://prove2.me/submissions/d3a17d36-a0e8-4308-82f9-b0cc3f87aa09

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
open Lyu2026GHZDepth

open Finset

theorem solution {N k : ℕ} (hk : 1 ≤ k) {π : QPartition N}
    (h : ∀ B ∈ π.parts, B.card ≤ k) : minBlocks N k ≤ π.parts.card := by
  have hsum := π.sum_card_parts
  have hle : ∑ B ∈ π.parts, B.card ≤ ∑ B ∈ π.parts, k := Finset.sum_le_sum h
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hle
  unfold minBlocks
  have : (N + k - 1) / k < π.parts.card + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.add_mul, one_mul]; omega
  omega


