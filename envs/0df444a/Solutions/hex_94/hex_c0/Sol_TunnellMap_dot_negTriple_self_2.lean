-- Prove2me | solution 2 for TunnellMap.dot_negTriple_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:57:44.156646+00:00
-- url     : https://prove2.me/submissions/af539959-57db-4cac-90c6-caffe13b72c2

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
set_option autoImplicit true
open TunnellMap
open OrderedGenerator
theorem solution (u : Triple) : dot (negTriple u) (negTriple u) = dot u u := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
