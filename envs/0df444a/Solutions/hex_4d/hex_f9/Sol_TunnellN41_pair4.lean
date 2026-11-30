-- Prove2me | solution 1 for TunnellN41.pair4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:22:33.533563+00:00
-- url     : https://prove2.me/submissions/c11b5545-3bd7-4562-9d24-23856a923021

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_14.hex_93.Thm_TunnellN41_aEquiv_symm_fst
import Theorems.hex_7d.hex_26.Thm_TunnellN41_tunnellMap41_apply
import Theorems.hex_f2.hex_9d.Thm_TunnellN41_exec_residual_apply
import Theorems.hex_6e.hex_4b.Thm_TunnellMap_Examples41_residualMap_41_coords
import Theorems.hex_0b.hex_ba.Thm_TunnellMap_Examples41_tunnellMapTotal41_eq


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution : (tunnellMap41 source4).1 = (0, -3, -1) := by
  have h : TunnellMap.paperTunnellMapExec pos41 squarefree41 t1 (bEquiv 41 source4) =
      (residualMapExec41 s4).1 :=
    exec_residual_apply pos41 squarefree41 t1 s4 _ rfl
  rw [tunnellMap41_apply, TunnellMap.Examples41.tunnellMapTotal41_eq, h, aEquiv_symm_fst,
    TunnellMap.Examples41.residualMap_41_coords.2.2.2]
end TunnellN41
