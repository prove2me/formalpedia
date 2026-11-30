-- Prove2me | solution 1 for TunnellMap.Examples41.targetRosterExec_41_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:12.391205+00:00
-- url     : https://prove2.me/submissions/7443ecba-bc8b-450c-a5d5-199834350624

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (targetRosterExec 41).map (fun t => t.1.1) =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨0, -3, -1⟩, ⟨0, -3, 1⟩] := by
  decide +kernel
end TunnellMap.Examples41
