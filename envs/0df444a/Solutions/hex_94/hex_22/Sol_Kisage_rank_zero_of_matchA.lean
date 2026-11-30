-- Prove2me | solution 1 for Kisage.rank_zero_of_matchA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:08:40.041056+00:00
-- url     : https://prove2.me/submissions/28c0cce2-6b46-4fab-9f3f-207459596907

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (declared : Option Value) (obs : Observed) (owner : Option OwnerEntry)
    (hMatch : isMatchA actor declared obs owner = true) :
    pathRank actor declared obs owner = 0 := by
  unfold pathRank
  simp [hMatch]
end Kisage
