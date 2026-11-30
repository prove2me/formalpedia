-- Prove2me | solution 1 for TunnellMap.Examples41.inverseByRerun_targets_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:34:59.852238+00:00
-- url     : https://prove2.me/submissions/ed9f3030-61e9-446b-85b4-2a1580e66eb4

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_77.hex_ac.Thm_TunnellMap_Examples41_targetRosterExec_41
import Theorems.hex_ec.hex_b4.Thm_TunnellMap_RecordDA_inverseByRerunExecK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (targetRosterExec 41).map (fun t => residualSourceLift (inverseExec41 t)) =
      [⟨2, 5, 2⟩, ⟨2, 5, -2⟩, ⟨-2, 5, 2⟩, ⟨-2, 5, -2⟩] := by
  rw [targetRosterExec_41]
  show [residualSourceLift (inverseByRerunExec squarefree41 s1 t1),
    residualSourceLift (inverseByRerunExec squarefree41 s1 t2),
    residualSourceLift (inverseByRerunExec squarefree41 s1 t3),
    residualSourceLift (inverseByRerunExec squarefree41 s1 t4)] = _
  rw [← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41,
    ← inverseByRerunExecK_eq (by norm_num) squarefree41 s1 8 fuelSuffices_41]
  decide +kernel
end TunnellMap.Examples41
