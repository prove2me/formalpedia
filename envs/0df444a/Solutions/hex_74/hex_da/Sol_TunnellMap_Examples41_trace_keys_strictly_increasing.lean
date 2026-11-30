-- Prove2me | solution 1 for TunnellMap.Examples41.trace_keys_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:09:57.032974+00:00
-- url     : https://prove2.me/submissions/66457f6e-852a-49ee-afc6-f40aa44a5433

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_96.hex_73.Thm_TunnellMap_keyLtExec_iff
attribute [local simp] TunnellMap.keyLtExec_iff



set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    genRecord1.key < genRecord2.key ∧ genRecord2.key < genRecord3.key ∧
      genRecord3.key < genRecord4.key := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← keyLtExec_iff]
      rfl
end TunnellMap.Examples41
