-- Prove2me | solution 1 for TunnellMap.Examples41.runWithTrace_terminalRun_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:30:04.739507+00:00
-- url     : https://prove2.me/submissions/1f0f9f23-1759-4182-9e63-b52f745d6aa6

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_89.hex_97.Thm_TunnellMap_RecordDA_runWithTrace_terminalRunExec


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (runWithTrace framesK41 8 init41).1 = terminalRunExec (framesExec squarefree41) :=
  runWithTrace_terminalRunExec (by norm_num) squarefree41 8 fuelSuffices_41
end TunnellMap.Examples41
