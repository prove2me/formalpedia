-- Prove2me | solution 1 for MechanismStoppingDualityCore.qLeDec_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:03:48.70306+00:00
-- url     : https://prove2.me/submissions/f6e84b99-eec3-45f8-ac4e-b94300ac74a8

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b : RatQ) : qLeDec a b = true ↔ qLe a b := by
  simp [qLeDec, qLe]
