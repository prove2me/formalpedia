-- Prove2me | solution 1 for TunnellMap.Examples41.parkingTotal_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:00:26.335943+00:00
-- url     : https://prove2.me/submissions/75ed7a73-081c-4394-bc26-b7bad3b71f02

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_52.hex_47.Thm_TunnellMap_Examples41_proposalCounts_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : ((sourceRosterExec 41).map proposalCount41).sum = 6 := by
  rw [proposalCounts_41]
  rfl
end TunnellMap.Examples41
