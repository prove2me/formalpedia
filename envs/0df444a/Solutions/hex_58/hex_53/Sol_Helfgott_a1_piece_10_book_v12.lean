-- Prove2me | solution 1 for Helfgott.a1_piece_10_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:04:58.517865+00:00
-- url     : https://prove2.me/submissions/f00af57c-e76c-424c-b7c2-e250fddac9fe

import Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12

open Real
open TernaryGoldbach.MinorArcs

theorem solution {L : ℝ} (haL : (41 : ℝ) ≤ L) (hLb : L ≤ 52) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact Helfgott.a1_tail_29_v12 (by linarith)
