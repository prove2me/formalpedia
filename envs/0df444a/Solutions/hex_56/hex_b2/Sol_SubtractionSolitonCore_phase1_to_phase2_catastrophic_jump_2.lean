-- Prove2me | solution 2 for SubtractionSolitonCore.phase1_to_phase2_catastrophic_jump
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:59:36.660282+00:00
-- url     : https://prove2.me/submissions/ea56ce67-269f-4b1d-bd36-8d68808a6f87

import Mathlib
import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k : Int) (hk : 3 ≤ k) :
    let b := 2 * k
    let c2 := (k + 1) * (2 * k - 1) - 1
    b + c2 = (k + 2) * (2 * k - 1) ∧
    (k * k - 2) * (2 * k - 1) < phase1PreperiodP k 0 k := by
  intro b c2
  constructor
  · show 2 * k + ((k + 1) * (2 * k - 1) - 1) = (k + 2) * (2 * k - 1)
    ring
  · unfold phase1PreperiodP
    nlinarith [mul_pos (show (0:Int) < k by omega) (show (0:Int) < k by omega)]
