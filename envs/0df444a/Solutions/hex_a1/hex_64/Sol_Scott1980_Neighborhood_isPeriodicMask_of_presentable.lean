-- Prove2me | solution 1 for Scott1980.Neighborhood.isPeriodicMask_of_presentable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:05.112663+00:00
-- url     : https://prove2.me/submissions/33fae530-d020-41de-ae23-fc75a69ced0c

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Theorems.hex_17.hex_ba.Thm_Scott1980_Neighborhood_isPeriodicMask_iff
import Theorems.hex_b8.hex_72.Thm_Scott1980_Neighborhood_levelSet_presentable_imp_self

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {k j m : ℕ} (hj : j ≤ k) {m' : ℕ}
    (h : levelSet j m' = levelSet k m) : isPeriodicMask k j m = 1 :=
  (isPeriodicMask_iff hj).2 (levelSet_presentable_imp_self hj h)
end Scott1980.Neighborhood
