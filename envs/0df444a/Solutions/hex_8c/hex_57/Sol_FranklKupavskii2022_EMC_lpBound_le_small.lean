-- Prove2me | solution 1 for FranklKupavskii2022.EMC.lpBound_le_small
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:24.87313+00:00
-- url     : https://prove2.me/submissions/a9d6dc48-1a54-42a2-ac67-5a68b103d5fc

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

open FranklKupavskii2022.EMC

def numTermQ (K i : ℕ) : ℚ :=
  ((i : ℚ) - 3) / (4 * i) * (2001 / 2000 : ℚ) ^ (i + 1) *
    ((K.descFactorial i : ℚ) * (i : ℚ) ^ (i + 1) /
      (((i + 1).factorial : ℚ) * (4997 / 3000 : ℚ) ^ i * (K : ℚ) ^ i)) *
    (1 - ((i : ℚ) + 1) / (5 / 3 * (K : ℚ))) ^ (K - i)

def numLpQ (K : ℕ) : ℚ :=
  3 / 4 * (1 - (1 - 1 / (4997 / 3000 * (K : ℚ))) ^ K) + ∑ i ∈ Finset.Icc 4 K, numTermQ K i

theorem numLp_cast (K : ℕ) : lpBound K = (numLpQ K : ℝ) := by
  unfold lpBound numLpQ lpTerm numTermQ
  push_cast
  rfl

theorem numCheck : ∀ K ∈ Finset.Icc 2 100, numLpQ K ≤ 399 / 1000 := by decide +kernel

theorem solution : ∀ K ∈ Finset.Icc 2 100, lpBound K ≤ 399 / 1000 := by
  intro K hK
  rw [numLp_cast]
  have h : ((numLpQ K : ℚ) : ℝ) ≤ ((399 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr (numCheck K hK)
  simpa using h
