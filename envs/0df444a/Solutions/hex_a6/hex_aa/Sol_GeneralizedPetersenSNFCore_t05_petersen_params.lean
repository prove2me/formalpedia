-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t05_petersen_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:02:05.416284+00:00
-- url     : https://prove2.me/submissions/2a34ef83-415c-43fc-ab8a-fe1173fe613b

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    nullityGP2A 5 = 0 ∧ gp2RankA 5 = 10 := by
  decide
