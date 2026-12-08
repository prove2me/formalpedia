-- Prove2me | solution 3 for FairSelling.reduction_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:58:34.200834+00:00
-- url     : https://prove2.me/submissions/478859ba-f442-4d84-836e-8b84c70f3f1c

import Mathlib
import Definitions.hex_b0.hex_62.Def_RequestProject_TwoThirdsReduction
set_option autoImplicit true
open FairSelling
theorem solution {L n0 n2 : ℕ} (hlow : n0 + 1 < L) (hhigh : L < 2 * n0)
    (hcard : L ≤ n0 + n2 + 1) :
    (L - n0 - 1 ≤ n2) ∧ L - 2 * (L - n0 - 1) = (n0 - (L - n0 - 1)) + 1 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
