-- Prove2me | solution 1 for TunnellMap.Examples5.aRepList5_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:13:53.32513+00:00
-- url     : https://prove2.me/submissions/71450d51-3b66-4f78-9067-2a68b5c9135e

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution : (aRepList 5).isEmpty = true := by decide
end TunnellMap.Examples5
