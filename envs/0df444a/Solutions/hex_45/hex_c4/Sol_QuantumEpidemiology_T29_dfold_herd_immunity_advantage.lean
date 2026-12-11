-- Prove2me | solution 1 for QuantumEpidemiology.T29_dfold_herd_immunity_advantage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:40.458003+00:00
-- url     : https://prove2.me/submissions/74ab8344-0646-4006-9437-c1cca28c6467

import Mathlib.Tactic

theorem solution (d s bs g : Int)
    (hd : 2 ≤ d) (hs : 0 < s) (hsup : g < bs) (_hg : 0 < g) :
    s * (bs - g) < d * s * (bs - g) := by
  have h1 : 0 < bs - g := by omega
  have h2 : 0 < s * (bs - g) := Int.mul_pos hs h1
  nlinarith
