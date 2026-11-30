-- Prove2me | solution 1 for TunnellMap.Examples41.completeFibreTable41_targets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:43:52.717914+00:00
-- url     : https://prove2.me/submissions/f3b5aedd-6400-4a3d-a04d-088905db8c03

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution :
    completeFibreTableTargets41.Perm ((aRepList 41).map Subtype.val) := by
  decide +kernel
end TunnellMap.Examples41
