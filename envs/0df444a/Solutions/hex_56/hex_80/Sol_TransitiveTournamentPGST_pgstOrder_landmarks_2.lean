-- Prove2me | solution 2 for TransitiveTournamentPGST.pgstOrder_landmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:23:54.241334+00:00
-- url     : https://prove2.me/submissions/770c98f2-2429-4704-80ed-f2e62ae76158

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution :
    pgstOrderFromOddPrimes 6 [3] = 3 ∧
    pgstOrderFromOddPrimes 9 [3] = 3 ∧
    pgstOrderFromOddPrimes 10 [5] = 10 ∧
    pgstOrderFromOddPrimes 14 [7] = 7 ∧
    pgstOrderFromOddPrimes 15 [3, 5] = 1 ∧
    pgstOrderFromOddPrimes 20 [5] = 10 ∧
    pgstOrderFromOddPrimes 21 [3, 7] = 3 ∧
    pgstOrderFromOddPrimes 30 [3, 5] = 1 ∧
    pgstOrderFromOddPrimes 55 [5, 11] = 5 ∧
    pgstOrderFromOddPrimes 63 [3, 7] = 3 ∧
    pgstOrderFromOddPrimes 68 [17] = 68 ∧
    pgstOrderFromOddPrimes 91 [7, 13] = 1 ∧
    pgstOrderFromOddPrimes 105 [3, 5, 7] = 1 ∧
    pgstOrderFromOddPrimes 130 [5, 13] = 2 ∧
    pgstOrderFromOddPrimes 136 [17] = 136 := by
  decide
