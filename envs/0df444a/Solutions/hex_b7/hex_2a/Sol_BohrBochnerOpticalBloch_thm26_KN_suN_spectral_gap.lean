-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm26_KN_suN_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:39:43.40806+00:00
-- url     : https://prove2.me/submissions/e8580bfa-c38a-44b9-9631-02d31445d208

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (N : Int) (hN : 2 <= N) :
    3 * N * N - (N * N + 2) = 2 * (N * N - 1) /\ 0 < N * N - 1 := by
  exact ⟨by ring, by nlinarith⟩
