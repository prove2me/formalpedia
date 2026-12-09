-- Prove2me | solution 1 for FrontierF133.chebV4_always_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:29:14.950454+00:00
-- url     : https://prove2.me/submissions/d515b4ec-8325-45a9-ac5b-923db6d7ae58

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
import Theorems.hex_96.hex_7e.Thm_FrontierF133_chebV4_pair_odd

open FrontierF133

theorem solution (m : Nat) : chebV4 m % 2 = 1 :=
  (chebV4_pair_odd m).1
