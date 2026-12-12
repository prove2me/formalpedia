-- Prove2me | solution 1 for WalshScramble.q24_golay_exact_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:42:23.861488+00:00
-- url     : https://prove2.me/submissions/d1bd2313-0038-462a-a544-f8fa54f52228

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution :
    let ballSz := binom 24 0 + binom 24 1 + binom 24 2 + binom 24 3
    let ballBd := 21 * binom 24 3
    let cov := 4096 * ballSz
    let sSz := 2 ^ 24 - cov
    ballSz = 2325 ∧ ballBd = 42504 ∧ sSz = 7254016 ∧ sSz * 2048 = 1771 * 2 ^ 23 ∧
    ballBd < sSz ∧ sSz < 2 ^ 23 := by
  decide
