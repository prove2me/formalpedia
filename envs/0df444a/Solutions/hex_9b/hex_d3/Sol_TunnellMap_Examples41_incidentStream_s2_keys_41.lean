-- Prove2me | solution 1 for TunnellMap.Examples41.incidentStream_s2_keys_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:56.856821+00:00
-- url     : https://prove2.me/submissions/5ecfd210-e6df-4056-a2f2-ef6ed5f35a01

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Theorems.hex_e4.hex_e3.Thm_TunnellMap_Examples41_fullTrace_keys_41
import Theorems.hex_40.hex_4f.Thm_TunnellMap_BlockGen_fullTrace_key_eq_incidentStream


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (incidentStream pos41 s2 (framesExec squarefree41 s2)).map
        (orbitEdgeKey pos41 ((bResidualInvolution 41).orbit s2)) =
      [representativeEdgeKey s2 t1, representativeEdgeKey s2 t4,
       representativeEdgeKey s2 t2, representativeEdgeKey s2 t3] := by
  rw [← fullTrace_key_eq_incidentStream pos41]
  exact fullTrace_keys_41.2.1
end TunnellMap.Examples41
