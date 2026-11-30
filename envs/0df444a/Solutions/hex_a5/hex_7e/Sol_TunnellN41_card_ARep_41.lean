-- Prove2me | solution 1 for TunnellN41.card_ARep_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:41.272321+00:00
-- url     : https://prove2.me/submissions/2553ba0b-74ed-4ce4-b24a-a9f149e1df01

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_73.hex_b3.Thm_TunnellMap_Examples41_card_ARep_41


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution : Nat.card (ARep 41) = 16 := by
  classical
  rw [Nat.card_congr (aEquiv 41), Nat.card_eq_fintype_card]
  exact TunnellMap.Examples41.card_ARep_41
end TunnellN41
