-- Prove2me | solution 1 for TunnellMap.Examples41.completeFibreTable41_certificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:38.035129+00:00
-- url     : https://prove2.me/submissions/d59b4a6f-3385-4116-a305-025d94a398d6

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_0b.hex_ba.Thm_TunnellMap_Examples41_tunnellMapTotal41_eq
import Theorems.hex_4c.hex_a1.Thm_TunnellMap_Examples41_executableMapGraphK41_complete_table
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_e6.hex_f8.Thm_TunnellMap_paperTunnellMapExecK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution :
    publicMapGraph41.Perm completeFibreTableEdges41 := by
  have hfun :
      (fun p : BRep 41 => (p.1, (tunnellMapTotal41 p).1)) =
        (fun p : BRep 41 =>
          (p.1, (paperTunnellMapExecK pos41 squarefree41 t1 8 p).1)) := by
    funext p
    congr 1
    rw [tunnellMapTotal41_eq,
      ← paperTunnellMapExecK_eq (by norm_num) pos41 squarefree41 t1 8
        fuelSuffices_41]
  rw [publicMapGraph41, hfun]
  exact executableMapGraphK41_complete_table
end TunnellMap.Examples41
