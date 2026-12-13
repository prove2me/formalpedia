-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonInterpolationDeviation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:28.278347+00:00
-- url     : https://prove2.me/submissions/2867d2cd-21c9-40e7-a0cf-474e96157dc6

import Mathlib

open Set
noncomputable section

theorem solution (N : ℝ → ℝ) (hN : MonotoneOn N (Ici 0)) (u : ℝ) (hu : 0 ≤ u) :
    let k : ℝ := (⌊u⌋₊ : ℕ)
    let s := u-k
    let X := N u-u
    let L := (1-s)*(N k-k)+s*(N (k+1)-(k+1))
    |X-L| ≤ N (k+1)-N k := by
  intro k s X L
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hku : k ≤ u := Nat.floor_le hu
  have huk : u < k+1 := Nat.lt_floor_add_one _
  have hs0 : 0 ≤ s := sub_nonneg.mpr hku
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hk := hN hk0 hu hku
  have hku' := hN hu (hk0.trans (le_add_of_nonneg_right zero_le_one)) huk.le
  have hδ : 0 ≤ N (k+1)-N k := sub_nonneg.mpr (hk.trans hku')
  have hA : 0 ≤ s*(N (k+1)-N k) := mul_nonneg hs0 hδ
  have hB : s*(N (k+1)-N k) ≤ N (k+1)-N k := mul_le_of_le_one_left hδ hs1
  have hE : X-L = N u-N k-s*(N (k+1)-N k) := by
    dsimp only [X,L,s]
    ring
  rw [hE,abs_le]
  constructor <;> linarith
