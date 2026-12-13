-- Prove2me | solution 1 for Helfgott.a1_numeric_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:16:03.306595+00:00
-- url     : https://prove2.me/submissions/fd1e61da-779d-4e4d-881a-2b54a24bbceb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
import Theorems.hex_15.hex_ef.Thm_Helfgott_a1_piece_0_book
import Theorems.hex_32.hex_15.Thm_Helfgott_a1_piece_1_book
import Theorems.hex_f1.hex_a4.Thm_Helfgott_a1_piece_2_book
import Theorems.hex_8b.hex_80.Thm_Helfgott_a1_piece_3_book
import Theorems.hex_42.hex_e4.Thm_Helfgott_a1_piece_4_book
import Theorems.hex_0e.hex_27.Thm_Helfgott_a1_piece_5_book
import Theorems.hex_9f.hex_43.Thm_Helfgott_a1_piece_6_book
import Theorems.hex_88.hex_fd.Thm_Helfgott_a1_piece_7_book
import Theorems.hex_b1.hex_58.Thm_Helfgott_a1_piece_8_book
import Theorems.hex_88.hex_3f.Thm_Helfgott_a1_piece_9_book
import Theorems.hex_7e.hex_71.Thm_Helfgott_a1_piece_10_book
import Theorems.hex_c4.hex_14.Thm_Helfgott_a1_piece_11_book
import Theorems.hex_ee.hex_15.Thm_Helfgott_a1_piece_asym_book
open TernaryGoldbach.MinorArcs
open Real

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  rcases le_or_gt L 16.4 with hp0 | hp0
  · exact Helfgott.a1_piece_0_book (by linarith) hp0
  rcases le_or_gt L 17.3 with hp1 | hp1
  · exact Helfgott.a1_piece_1_book (by linarith) hp1
  rcases le_or_gt L 18.3 with hp2 | hp2
  · exact Helfgott.a1_piece_2_book (by linarith) hp2
  rcases le_or_gt L 19.5 with hp3 | hp3
  · exact Helfgott.a1_piece_3_book (by linarith) hp3
  rcases le_or_gt L 21 with hp4 | hp4
  · exact Helfgott.a1_piece_4_book (by linarith) hp4
  rcases le_or_gt L 23 with hp5 | hp5
  · exact Helfgott.a1_piece_5_book (by linarith) hp5
  rcases le_or_gt L 25.5 with hp6 | hp6
  · exact Helfgott.a1_piece_6_book (by linarith) hp6
  rcases le_or_gt L 29 with hp7 | hp7
  · exact Helfgott.a1_piece_7_book (by linarith) hp7
  rcases le_or_gt L 34 with hp8 | hp8
  · exact Helfgott.a1_piece_8_book (by linarith) hp8
  rcases le_or_gt L 41 with hp9 | hp9
  · exact Helfgott.a1_piece_9_book (by linarith) hp9
  rcases le_or_gt L 52 with hp10 | hp10
  · exact Helfgott.a1_piece_10_book (by linarith) hp10
  rcases le_or_gt L 70 with hp11 | hp11
  · exact Helfgott.a1_piece_11_book (by linarith) hp11
  exact Helfgott.a1_piece_asym_book (by linarith)
