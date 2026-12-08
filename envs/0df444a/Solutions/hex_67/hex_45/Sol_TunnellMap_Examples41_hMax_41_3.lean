-- Prove2me | solution 3 for TunnellMap.Examples41.hMax_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:11.180473+00:00
-- url     : https://prove2.me/submissions/bd0ae9a8-c4c6-434d-8b9b-490316a89ce6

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
