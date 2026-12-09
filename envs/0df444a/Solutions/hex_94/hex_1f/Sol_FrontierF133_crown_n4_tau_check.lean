-- Prove2me | solution 1 for FrontierF133.crown_n4_tau_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:30:37.483187+00:00
-- url     : https://prove2.me/submissions/a5ad37ab-b25a-4a69-80a3-ab177b67c86f

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution :
    (4 - 2) * (4 * (4 - 2)) ^ (4 - 3) * (4 * (4 - 1) * (4 - 2)) = 384 := by decide
