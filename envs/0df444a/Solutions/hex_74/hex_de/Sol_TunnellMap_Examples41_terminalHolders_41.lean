-- Prove2me | solution 1 for TunnellMap.Examples41.terminalHolders_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:07.863284+00:00
-- url     : https://prove2.me/submissions/bbc2e0b2-f9ed-4e7e-a784-8d4da7c43c9d

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_40.hex_98.Thm_TunnellMap_Examples41_terminalHeld_41
import Theorems.hex_af.hex_60.Thm_TunnellMap_Examples41_residual_lifts


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t1)).map Prod.fst = some s1 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t2)).map Prod.fst = some s2 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t3)).map Prod.fst = some s4 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t4)).map Prod.fst = some s3 := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := residual_lifts
  obtain ⟨g1, g2, g3, g4⟩ := terminalHeld_41
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, g1]; rfl
  · rw [h2, g2]; rfl
  · rw [h3, g3]; rfl
  · rw [h4, g4]; rfl
end TunnellMap.Examples41
