-- Prove2me | solution 1 for DephasingAugmentedBsm.thm04_lsigma_coherence_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:04:56.317036+00:00
-- url     : https://prove2.me/submissions/a75878d7-b37c-498b-8425-97de46c41a33

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (S pa pb : Int) :
    (3 * S - 2 * pa - 2 * pb) + (2 * pa + 2 * pb) = 3 * S := by
  omega
