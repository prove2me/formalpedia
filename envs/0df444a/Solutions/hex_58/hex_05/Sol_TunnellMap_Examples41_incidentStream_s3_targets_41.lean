-- Prove2me | solution 1 for TunnellMap.Examples41.incidentStream_s3_targets_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:28:10.903158+00:00
-- url     : https://prove2.me/submissions/d3d56c6a-f729-43b1-97c6-8d37f9b8dd6c

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Theorems.hex_88.hex_81.Thm_TunnellMap_Examples41_fullTrace_targets_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (incidentStream pos41 s3 (framesExec squarefree41 s3)).map
        (orbitTargetLift pos41) =
      [residualTargetLift t4, residualTargetLift t2, residualTargetLift t3,
       residualTargetLift t1] := by
  rw [← fullTrace_target_eq_incidentStream pos41]
  exact fullTrace_targets_41.2.2.1
end TunnellMap.Examples41
