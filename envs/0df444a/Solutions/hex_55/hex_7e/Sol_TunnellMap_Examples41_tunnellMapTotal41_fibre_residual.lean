-- Prove2me | solution 1 for TunnellMap.Examples41.tunnellMapTotal41_fibre_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:00:36.661572+00:00
-- url     : https://prove2.me/submissions/c57a1bdb-3781-4bb4-8b1a-e3eefbee3959

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_0b.hex_ba.Thm_TunnellMap_Examples41_tunnellMapTotal41_eq
import Theorems.hex_fc.hex_15.Thm_TunnellMap_Examples41_fibre_residual_41


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution (p : BRep 41) :
    tunnellMapTotal41 p = targetResidual41 ↔
      p = sourceResidual41a ∨ p = sourceResidual41b := by
  rw [tunnellMapTotal41_eq]
  exact fibre_residual_41 p
end TunnellMap.Examples41
