-- Prove2me | solution 3 for TunnellMap.Examples41.b_total_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:56.990596+00:00
-- url     : https://prove2.me/submissions/586a556b-d234-4e86-8664-894029a44d11

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution : bRepresentations41.card = 32 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bRepresentations41.card; first | rfl | omega | ring | norm_num | simp_all | grind)
