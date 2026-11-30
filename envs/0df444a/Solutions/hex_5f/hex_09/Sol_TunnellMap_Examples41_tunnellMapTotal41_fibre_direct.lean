-- Prove2me | solution 1 for TunnellMap.Examples41.tunnellMapTotal41_fibre_direct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:59:43.841864+00:00
-- url     : https://prove2.me/submissions/5bf1b13e-c422-4a4d-8cc3-1444c6ec66f1

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_0b.hex_ba.Thm_TunnellMap_Examples41_tunnellMapTotal41_eq
import Theorems.hex_95.hex_89.Thm_TunnellMap_Examples41_fibre_direct_41


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution (p : BRep 41) :
    tunnellMapTotal41 p = targetDirect41 ↔
      p = sourceDirect41a ∨ p = sourceDirect41b := by
  rw [tunnellMapTotal41_eq]
  exact fibre_direct_41 p
end TunnellMap.Examples41
