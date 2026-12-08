-- Prove2me | solution 1 for YM181.weighted_orbit_contraction_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:17:53.782109+00:00
-- url     : https://prove2.me/submissions/ea06697f-11b2-46dd-be2a-89c2f7c3879c

import Theorems.hex_15.hex_84.Thm_YM181_sub_add_cancel_c

open YM181

theorem solution (out_w w : Nat) (h : out_w < w) :
    0 < w - out_w ∧ (w - out_w) + out_w = w := by
  refine ⟨?_, sub_add_cancel_c w out_w (Nat.le_of_lt h)⟩
  induction out_w generalizing w with
  | zero =>
    rw [Nat.sub_zero]
    exact h
  | succ k ih =>
    cases w with
    | zero => cases h
    | succ w' =>
      rw [Nat.succ_sub_succ]
      exact ih w' (Nat.lt_of_succ_lt_succ h)
