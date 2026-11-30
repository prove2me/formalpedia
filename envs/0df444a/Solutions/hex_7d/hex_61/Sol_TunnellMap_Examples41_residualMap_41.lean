-- Prove2me | solution 1 for TunnellMap.Examples41.residualMap_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:02.614197+00:00
-- url     : https://prove2.me/submissions/062a2004-f8dd-4ea0-ace9-174fafddf3c3

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_8e.hex_cf.Thm_TunnellMap_RecordDA_residualMapExecK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    residualMapExec41 s1 = negAResidual t1 ∧
      residualMapExec41 s2 = negAResidual t2 ∧
      residualMapExec41 s3 = t4 ∧
      residualMapExec41 s4 = t3 := by
  show residualMapExec pos41 squarefree41 t1 s1 = _ ∧
    residualMapExec pos41 squarefree41 t1 s2 = _ ∧
    residualMapExec pos41 squarefree41 t1 s3 = _ ∧
    residualMapExec pos41 squarefree41 t1 s4 = _
  rw [← residualMapExecK_eq (by norm_num) pos41 squarefree41 t1 8 fuelSuffices_41,
    ← residualMapExecK_eq (by norm_num) pos41 squarefree41 t1 8 fuelSuffices_41,
    ← residualMapExecK_eq (by norm_num) pos41 squarefree41 t1 8 fuelSuffices_41,
    ← residualMapExecK_eq (by norm_num) pos41 squarefree41 t1 8 fuelSuffices_41]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
end TunnellMap.Examples41
