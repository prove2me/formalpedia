-- Prove2me | solution 1 for Helfgott.b_numeric_cert_S
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T16:01:15.902045+00:00
-- url     : https://prove2.me/submissions/7e4594ab-a4ca-432e-98cf-c56c3da583f4

import Mathlib
import Definitions.hex_fe.hex_bb.Def_B1Certs4S
open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :

    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by

  rcases le_or_gt L 17 with hp0 | hp0

  · exact TernaryGoldbach.MinorArcs.b_piece_0 (by linarith) hp0

  rcases le_or_gt L 18.78 with hp1 | hp1

  · exact TernaryGoldbach.MinorArcs.b_piece_1 (by linarith) hp1

  rcases le_or_gt L 21 with hp2 | hp2

  · exact TernaryGoldbach.MinorArcs.b_piece_2 (by linarith) hp2

  rcases le_or_gt L 25 with hp3 | hp3

  · exact TernaryGoldbach.MinorArcs.b_piece_3 (by linarith) hp3

  rcases le_or_gt L 30 with hp4 | hp4

  · exact TernaryGoldbach.MinorArcs.b_piece_4 (by linarith) hp4

  rcases le_or_gt L 40 with hp5 | hp5

  · exact TernaryGoldbach.MinorArcs.b_piece_5 (by linarith) hp5

  rcases le_or_gt L 55 with hp6 | hp6

  · exact TernaryGoldbach.MinorArcs.b_piece_6 (by linarith) hp6

  exact TernaryGoldbach.MinorArcs.b_piece_asym (by linarith)

