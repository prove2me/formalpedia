-- Prove2me | solution 1 for OpenProblems.QEDE076.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:36:31.993857+00:00
-- url     : https://prove2.me/submissions/86b3f59e-b907-426c-94ba-182c30ac725d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076
import Theorems.hex_ca.hex_22.Thm_OpenProblems_QEDE076_four_le_numAssemblies
import Theorems.hex_32.hex_db.Thm_OpenProblems_QEDE076_exists_jigsaw_numAssemblies_le_four

open OpenProblems.QEDE076

theorem solution : Claim := by
  obtain ⟨C, hC, h⟩ := OpenProblems.QEDE076.exists_jigsaw_numAssemblies_le_four
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨k, hk, side, hvalid, hle⟩ := h n hn
  exact ⟨k, hk, side, hvalid,
    le_antisymm hle (OpenProblems.QEDE076.four_le_numAssemblies hn side hvalid)⟩
