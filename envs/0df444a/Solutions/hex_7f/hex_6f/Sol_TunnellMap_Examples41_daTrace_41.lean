-- Prove2me | solution 1 for TunnellMap.Examples41.daTrace_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:43:08.995191+00:00
-- url     : https://prove2.me/submissions/1f092a26-524e-4b96-935b-8047d3aa4e5a

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    daEvents41 =
      [⟨s1, ⟨-4, -3, 0⟩, key41 5 1 (-1) (-1), -1, DAOutcome.accept⟩,
       ⟨s2, ⟨-4, -3, 0⟩, key41 5 1 (-1) 1, -1, DAOutcome.reject⟩,
       ⟨s3, ⟨0, -3, 4⟩, key41 5 1 (-1) (-1), 1, DAOutcome.accept⟩,
       ⟨s4, ⟨0, -3, -4⟩, key41 5 1 (-1) 1, 1, DAOutcome.accept⟩,
       ⟨s2, ⟨0, -3, 4⟩, key41 5 1 1 1, -1, DAOutcome.reject⟩,
       ⟨s2, ⟨-4, 3, 0⟩, key41 20 1 (-4) 1, -1, DAOutcome.accept⟩] := by
  show (runWithTrace framesK41 8 init41).2 = _
  decide +kernel
end TunnellMap.Examples41
