-- Prove2me | solution 1 for TwistedTorusOddEven.thm4_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:16:10.730851+00:00
-- url     : https://prove2.me/submissions/7198dc85-77ad-4994-8067-b2e0541d353a

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution :
    lam0 1 4 = 63 ∧
    chebA 1 2 = 49 ∧
    chebB 1 2 = 109 ∧
    lam0 2 6 = 250 ∧
    chebA 2 3 = 1952 ∧
    lam0 4 10 = 1296 ∧
    gaussMu 3 9 = 1 ∧
    gaussMu 6 9 = 2 ∧
    gaussMu 4 5 = 2 ∧
    (1 + 2 * 4 * 3 + 2 * gaussMu 3 9 = 27) ∧
    (1 + 2 * 4 * 6 + 2 * gaussMu 6 9 = 53) ∧
    (1 + 2 * 2 * 4 + 2 * gaussMu 4 5 = 21) := by
  decide
