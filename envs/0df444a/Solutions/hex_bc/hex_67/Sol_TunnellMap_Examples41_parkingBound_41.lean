-- Prove2me | solution 1 for TunnellMap.Examples41.parkingBound_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:35:29.060959+00:00
-- url     : https://prove2.me/submissions/0de99b7c-e4a3-444c-9f73-b6aeeba83955

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_c0.hex_24.Thm_TunnellMap_Examples41_parkingTotal_41
import Theorems.hex_41.hex_fe.Thm_TunnellMap_Examples41_sourceRosterExec_41


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    ((sourceRosterExec 41).map proposalCount41).sum ≤
      (sourceRosterExec 41).length * ((sourceRosterExec 41).length + 1) / 2 := by
  rw [parkingTotal_41, sourceRosterExec_41]
  norm_num
end TunnellMap.Examples41
