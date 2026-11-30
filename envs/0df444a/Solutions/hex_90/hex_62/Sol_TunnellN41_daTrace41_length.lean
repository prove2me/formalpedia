-- Prove2me | solution 1 for TunnellN41.daTrace41_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:49:08.843646+00:00
-- url     : https://prove2.me/submissions/c6c6d1e0-a31e-4ae1-8a43-c41f71abd5ae

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_dd.hex_da.Thm_TunnellN41_daTrace41_eq

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution : daTrace41.length = 6 := by
  rw [daTrace41_eq]; rfl
end TunnellN41
