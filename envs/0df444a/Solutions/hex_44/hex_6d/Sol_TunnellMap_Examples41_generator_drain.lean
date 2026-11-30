-- Prove2me | solution 1 for TunnellMap.Examples41.generator_drain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:08:20.389379+00:00
-- url     : https://prove2.me/submissions/9f42f7ec-d073-40d3-9044-b62a0dceb8f8

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_08.hex_e5.Thm_TunnellMap_Examples41_generator_full_trace
import Theorems.hex_99.hex_59.Thm_TunnellMap_BlockGen_drain_initial


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    drain s2 frame41 GenState.initial =
      [genRecord1, genRecord2, genRecord3, genRecord4] := by
  rw [drain_initial]
  exact generator_full_trace
end TunnellMap.Examples41
