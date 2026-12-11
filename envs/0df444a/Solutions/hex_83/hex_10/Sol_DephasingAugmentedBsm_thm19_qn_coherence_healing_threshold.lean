-- Prove2me | solution 1 for DephasingAugmentedBsm.thm19_qn_coherence_healing_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:08:59.431329+00:00
-- url     : https://prove2.me/submissions/30f7ca07-77cc-46aa-a51f-8dce451fdf25

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (n a b g : Int) :
    (2 * n + 1) * a - b + 4 * g ≥ 0 ↔ 4 * g ≥ b - (2 * n + 1) * a := by
  omega
