-- Prove2me | solution 1 for TransitiveTournamentPGST.euler_phase_sum_exact_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:21:44.375766+00:00
-- url     : https://prove2.me/submissions/4c9eeb5d-e54c-413c-8df1-d1e1cf51c6d4

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (q a m : Int) :
    (q * a + m * q * (q - 1)) - q * (q * a) = q * (q - 1) * (m - a) := by
  grind
