-- Prove2me | solution 1 for Helfgott.a1_piece_8_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:04:52.753693+00:00
-- url     : https://prove2.me/submissions/3ff60e58-1a65-48ca-a6f8-1e0da4f13280

import Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12

open Real
open TernaryGoldbach.MinorArcs

theorem solution {L : ℝ} (haL : (29 : ℝ) ≤ L) (hLb : L ≤ 34) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact Helfgott.a1_tail_29_v12 (by linarith)
