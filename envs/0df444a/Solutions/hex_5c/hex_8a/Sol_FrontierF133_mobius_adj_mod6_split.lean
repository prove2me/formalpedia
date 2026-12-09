-- Prove2me | solution 1 for FrontierF133.mobius_adj_mod6_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:30:20.884399+00:00
-- url     : https://prove2.me/submissions/6ae1c608-f979-488f-93c9-90cd32f65594

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (n : Nat) (h3 : 3 ∣ n) :
    (n % 2 = 1 → n % 6 = 3) ∧ (n % 2 = 0 → n % 6 = 0) := by
  constructor <;> omega
