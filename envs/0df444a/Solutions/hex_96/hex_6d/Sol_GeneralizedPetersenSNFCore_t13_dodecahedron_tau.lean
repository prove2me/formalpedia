-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t13_dodecahedron_tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:04:04.434279+00:00
-- url     : https://prove2.me/submissions/e072fb4b-28fd-4b26-afbe-2f6f4f9fe0ea

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    10 * 720^2 = 5184000 ∧ 2 * 12 * 60 * 60 * 60 = 5184000 := by
  decide
