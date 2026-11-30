-- Prove2me | solution 1 for TunnellMap.Examples41.sourceRosterExec_41_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:19.144495+00:00
-- url     : https://prove2.me/submissions/3fa7c9c1-345f-4f83-b747-d906894a3dc6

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
    (sourceRosterExec 41).map (fun s => s.1.1) =
      [⟨-2, -5, -1⟩, ⟨-2, -5, 1⟩, ⟨-2, 5, -1⟩, ⟨-2, 5, 1⟩] := by
  decide +kernel
end TunnellMap.Examples41
