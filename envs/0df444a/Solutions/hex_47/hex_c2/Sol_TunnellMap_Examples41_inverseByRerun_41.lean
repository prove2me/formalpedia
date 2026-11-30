-- Prove2me | solution 1 for TunnellMap.Examples41.inverseByRerun_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:53.740933+00:00
-- url     : https://prove2.me/submissions/5c14191d-4322-49bb-92d5-101f9231a9fa

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_7d.hex_61.Thm_TunnellMap_Examples41_residualMap_41
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_ec.hex_b4.Thm_TunnellMap_RecordDA_inverseByRerunExecK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    inverseExec41 (residualMapExec41 s1) = s1 ∧
      inverseExec41 (residualMapExec41 s2) = s2 ∧
      inverseExec41 (residualMapExec41 s3) = s3 ∧
      inverseExec41 (residualMapExec41 s4) = s4 := by
  obtain ⟨m1, m2, m3, m4⟩ := residualMap_41
  show inverseByRerunExec squarefree41 s1 (residualMapExec41 s1) = _ ∧
    inverseByRerunExec squarefree41 s1 (residualMapExec41 s2) = _ ∧
    inverseByRerunExec squarefree41 s1 (residualMapExec41 s3) = _ ∧
    inverseByRerunExec squarefree41 s1 (residualMapExec41 s4) = _
  rw [m1, m2, m3, m4,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
end TunnellMap.Examples41
