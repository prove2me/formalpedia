-- Prove2me | solution 1 for TunnellMap.Examples41.executableMapGraphK41_complete_table
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:57.945248+00:00
-- url     : https://prove2.me/submissions/38812795-316c-4f22-a94a-98c226d9c040

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution :
    executableMapGraphK41.Perm completeFibreTableEdges41 := by
  decide +kernel
end TunnellMap.Examples41
