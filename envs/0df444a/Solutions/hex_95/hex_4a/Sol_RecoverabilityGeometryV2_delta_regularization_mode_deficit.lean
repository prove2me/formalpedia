-- Prove2me | solution 1 for RecoverabilityGeometryV2.delta_regularization_mode_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:50:49.251839+00:00
-- url     : https://prove2.me/submissions/a9db83b9-f9f4-4f47-86ae-b5504336a577

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (lam delta : Int) (hlam : lam >= 0) (hdel : delta > 0) :
    lam < lam + delta ∧ lam + delta > 0 := by
  constructor <;> omega
