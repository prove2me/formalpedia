-- Prove2me | solution 1 for Airr_8Q9A9K.famV_div64
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:24:31.015218+00:00
-- url     : https://prove2.me/submissions/5aee1d7f-3baa-4205-999d-58dfa041b6a0

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_4b.hex_2d.Thm_Airr_8Q9A9K_cube_lin1
import Theorems.hex_44.hex_47.Thm_Airr_8Q9A9K_famV_div16
import Theorems.hex_47.hex_72.Thm_Airr_8Q9A9K_sq_lin1
import Theorems.hex_fa.hex_b9.Thm_Airr_8Q9A9K_twoparam_odd_sq_mod8

open Airr_8Q9A9K

theorem solution (x y z64 : Int) (hy_odd : y % 2 = 1)
    (heq64 : x ^ 3 + y ^ 4 = 64 * z64) : (3 * x + 2 * y ^ 2 + 1) % 64 = 0 := by
  have h16 := famV_div16 x y z64 hy_odd heq64
  have hy2_mod8 : y ^ 2 % 8 = 1 := by
    have h := twoparam_odd_sq_mod8 y hy_odd 1
    rw [Int.pow_one] at h; exact h
  have hs : ∃ s : Int, x = -1 + 16 * s := ⟨(x + 1) / 16, by omega⟩
  have ht : ∃ t : Int, y ^ 2 = 1 + 8 * t := ⟨(y ^ 2 - 1) / 8, by omega⟩
  rcases hs with ⟨s, hxs⟩
  rcases ht with ⟨t, hyt⟩
  have hx3 : x ^ 3 = -1 + 48 * s + (-768) * (s * s) + 4096 * (s * s * s) := by
    rw [hxs, cube_lin1 (-1) 16 s]; omega
  have hy4 : y ^ 4 = 1 + 16 * t + 64 * (t * t) := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by rw [← Int.pow_mul]
    rw [this, hyt, sq_lin1 1 8 t]; omega
  have hsum : (48 * s + 16 * t) % 64 = 0 := by omega
  rw [hxs, hyt]; omega
