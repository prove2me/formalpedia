-- Prove2me | solution 1 for TunnellMap.Examples41.hMax_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:06:39.510659+00:00
-- url     : https://prove2.me/submissions/94531a94-1340-49e4-9ad5-60a53aa54c42

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution : hMax 41 = 20 := by decide
end TunnellMap.Examples41
