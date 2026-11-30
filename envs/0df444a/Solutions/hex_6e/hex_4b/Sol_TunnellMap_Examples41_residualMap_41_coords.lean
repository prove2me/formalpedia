-- Prove2me | solution 1 for TunnellMap.Examples41.residualMap_41_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:33.344173+00:00
-- url     : https://prove2.me/submissions/349067e1-1982-4920-bd48-e40a60eeb016

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_7d.hex_61.Thm_TunnellMap_Examples41_residualMap_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (residualMapExec41 s1).1.1 = ⟨4, 3, 0⟩ ∧
      (residualMapExec41 s2).1.1 = ⟨4, -3, 0⟩ ∧
      (residualMapExec41 s3).1.1 = ⟨0, -3, 1⟩ ∧
      (residualMapExec41 s4).1.1 = ⟨0, -3, -1⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := residualMap_41
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
end TunnellMap.Examples41
