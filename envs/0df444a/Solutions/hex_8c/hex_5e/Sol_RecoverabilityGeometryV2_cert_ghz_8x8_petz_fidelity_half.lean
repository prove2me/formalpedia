-- Prove2me | solution 1 for RecoverabilityGeometryV2.cert_ghz_8x8_petz_fidelity_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:51:51.073142+00:00
-- url     : https://prove2.me/submissions/5ec6d08f-ded1-41e3-836e-388c9c9dd0f9

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution :
    ghzMarginalsDiagonalAndIdempotent = true ∧
    trRhoGHZ2 = 2 ∧
    trSigmaGHZ2 = 2 ∧
    trRhoSigmaGHZ4 = 2 := by
  decide
