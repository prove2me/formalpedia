-- Prove2me | solution 2 for BinaryTrinomials.pow4_mono_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:13:04.538606+00:00
-- url     : https://prove2.me/submissions/7d5038b2-3c9a-4114-9869-6483b3811958

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_ce.hex_3f.Thm_BinaryTrinomials_pow4_succ

open BinaryTrinomials

theorem solution (a b : Nat) (h : a ≤ b) : pow4 a ≤ pow4 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [pow4_succ]
    omega
