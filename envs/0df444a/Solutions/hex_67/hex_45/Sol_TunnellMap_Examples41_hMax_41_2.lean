-- Prove2me | solution 2 for TunnellMap.Examples41.hMax_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:38.78105+00:00
-- url     : https://prove2.me/submissions/1154ac3d-9154-47aa-8126-c0ea85eda106

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
theorem solution : hMax 41 = 20 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
