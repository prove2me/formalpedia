-- Prove2me | solution 2 for StabilizerExtentGeometry.mana_extent_strict_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:09:28.740594+00:00
-- url     : https://prove2.me/submissions/e6fd30ea-a4ef-4251-b0b8-656b64e5794e

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    3 * 3 < 5 * 2 ∧
    5 * 5 < 3 * (3 * 3) ∧
    3 < 2 * 2 := by
  decide
