-- Prove2me | solution 1 for LefebvreVariations.catalanMersenne_prime_of_le_four
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:34:42.566467+00:00
-- url     : https://prove2.me/submissions/9c4ff063-82f7-4c78-9883-c4f10ff08f3d

import Mathlib
import Definitions.hex_1f.hex_ed.Def_FCP_Mersenne
open FCP.Mersenne

theorem solution (n : ℕ) (hn : n ≤ 4) : Nat.Prime (catalanMersenne n) := by
  interval_cases n
  · norm_num [catalanMersenne]
  · norm_num [catalanMersenne]
  · norm_num [catalanMersenne]
  · norm_num [catalanMersenne]
  · have h : catalanMersenne 4 = mersenne 127 := by norm_num [catalanMersenne, mersenne]
    rw [h]
    exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
