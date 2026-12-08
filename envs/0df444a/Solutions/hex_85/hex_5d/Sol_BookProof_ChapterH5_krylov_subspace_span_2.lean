-- Prove2me | solution 2 for BookProof.ChapterH5.krylov_subspace_span
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:46:37.003931+00:00
-- url     : https://prove2.me/submissions/1ef83e3a-ec57-4e87-b120-0f0109d43e99

-- Generated from ChapterH5.lean — theorem BookProof.ChapterH5.krylov_subspace_span
import Mathlib
import Definitions.hex_f7.hex_12.Def_ChapterH5
open BookProof.ChapterH5


noncomputable section



variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {H : E →ₗ[K] E} {v : E}
theorem solution (H : E →ₗ[K] E) (v : E) (m : ℕ) :
    krylovSpan H v m = Submodule.span K {x | ∃ i < m, x = (H ^ i) v} := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
