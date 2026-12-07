-- Prove2me | solution 2 for TunnellMap.Examples5.aRepList5_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:23.602678+00:00
-- url     : https://prove2.me/submissions/217e15d7-b82b-459b-9e3f-b182d6f861bd

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
theorem solution : (aRepList 5).isEmpty = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
