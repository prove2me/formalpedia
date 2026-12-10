-- Prove2me | solution 1 for TransitiveTournamentPGST.universal_gap_lt_two_over_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:21:07.36231+00:00
-- url     : https://prove2.me/submissions/9e8f4474-ba26-4fd0-bed7-067733efff4c

import Mathlib.Tactic

theorem solution (q a b : Nat) (hq : q ≥ 3) (hb : b ≥ 1) (hdelta : 2 * a ≤ b) :
    16 * a * a < 2 * b * b * q * (q + 3) := by
  have h1 : 4 * a * a ≤ b * b := by nlinarith
  have h2 : 0 < b * b := by positivity
  have h3 : 6 ≤ q * (q + 3) := by nlinarith
  nlinarith
