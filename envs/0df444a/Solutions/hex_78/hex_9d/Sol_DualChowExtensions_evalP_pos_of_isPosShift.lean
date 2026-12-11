-- Prove2me | solution 1 for DualChowExtensions.evalP_pos_of_isPosShift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:14:26.020461+00:00
-- url     : https://prove2.me/submissions/38d8f746-c20b-4cfc-9004-61d31e2deaed

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_bd.hex_cf.Thm_DualChowExtensions_evalP_nonneg_of_allNonneg
import Theorems.hex_2d.hex_32.Thm_DualChowExtensions_evalP_shift

open DualChowExtensions

theorem solution (c q : Int) (hq : c ≤ q) (p : List Int)
    (h : isPosShift c p = true) : 0 < evalP q p := by
  have hsh : evalP (q - c) (polyShift c p) = evalP q p := by
    have heq : q - c + c = q := by omega
    rw [evalP_shift, heq]
  rw [← hsh]
  unfold isPosShift at h
  cases hs : polyShift c p with
  | nil => rw [hs] at h; cases h
  | cons a as =>
    rw [hs] at h
    dsimp only at h
    have ha_b : decide (0 < a) = true := by
      cases h1 : decide (0 < a)
      · rw [h1] at h; cases h
      · rfl
    have has_b : allNonneg as = true := by
      rw [ha_b] at h; exact h
    have ha : 0 < a := of_decide_eq_true ha_b
    have hrest : 0 ≤ evalP (q - c) as := evalP_nonneg_of_allNonneg (q - c) (by omega) as has_b
    have hmul : 0 ≤ (q - c) * evalP (q - c) as := Int.mul_nonneg (by omega) hrest
    change 0 < a + (q - c) * evalP (q - c) as
    omega
