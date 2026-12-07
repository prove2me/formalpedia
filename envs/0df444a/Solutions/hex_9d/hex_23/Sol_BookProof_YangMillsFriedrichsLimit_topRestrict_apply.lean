-- Prove2me | solution 1 for BookProof.YangMillsFriedrichsLimit.topRestrict_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:21.660487+00:00
-- url     : https://prove2.me/submissions/ebbe6057-e849-4fdf-b972-d810fb6d2f6f

-- Generated from ChapterYangMillsFriedrichsLimit.lean — theorem BookProof.YangMillsFriedrichsLimit.topRestrict_apply
import Mathlib
import Definitions.hex_a2.hex_fb.Def_ChapterYangMillsFriedrichsLimit
open BookProof.YangMillsFriedrichsLimit








open BookProof.FarisLavine BookProof.YangMillsFriedrichs



variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution (A : F →L[ℂ] F) (x : (⊤ : Submodule ℂ F)) :
    topRestrict A x = A (x : F) := by 
  rfl
