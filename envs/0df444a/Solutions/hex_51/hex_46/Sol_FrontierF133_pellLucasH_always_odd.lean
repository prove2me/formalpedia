-- Prove2me | solution 1 for FrontierF133.pellLucasH_always_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:31:21.824716+00:00
-- url     : https://prove2.me/submissions/424d805d-a741-4eba-8159-38d0850f9b52

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
import Theorems.hex_df.hex_4e.Thm_FrontierF133_pellLucasH_pair_odd

open FrontierF133

theorem solution (m : Nat) : pellLucasH m % 2 = 1 :=
  (pellLucasH_pair_odd m).1
