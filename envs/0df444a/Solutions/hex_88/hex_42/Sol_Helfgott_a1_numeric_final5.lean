-- Prove2me | solution 1 for Helfgott.a1_numeric_final5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T03:02:39.01413+00:00
-- url     : https://prove2.me/submissions/66a5b3a9-0780-49d5-81af-04759176a892

import Theorems.hex_cd.hex_98.Thm_Helfgott_a1_numeric_book_v12

open Real
open TernaryGoldbach.MinorArcs

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  exact Helfgott.a1_numeric_book_v12 hL
