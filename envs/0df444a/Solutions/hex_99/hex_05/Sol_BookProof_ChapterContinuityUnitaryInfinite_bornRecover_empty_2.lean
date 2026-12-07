-- Prove2me | solution 2 for BookProof.ChapterContinuityUnitaryInfinite.bornRecover_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:58.416073+00:00
-- url     : https://prove2.me/submissions/9bfcda8a-e6ac-4424-8de0-aa0c28b85571

-- Generated from ChapterContinuityUnitaryInfinite.lean — theorem BookProof.ChapterContinuityUnitaryInfinite.bornRecover_empty
import Mathlib
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitaryInfinite







open scoped ENNReal InnerProductSpace
theorem solution (v : LinfZ) (t : ℝ) (psi : L2Z) : bornRecover v t psi ∅ = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
