-- Prove2me | solution 1 for ReinhartNDL.cert_n6_lollipop_beats_path_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:42:22.400484+00:00
-- url     : https://prove2.me/submissions/1f500f7e-b278-47a9-9df9-9e0d5361a649

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution :
    (197 * 1000 < 125 * 1578) ∧ (1578 < 1579) := by
  decide
