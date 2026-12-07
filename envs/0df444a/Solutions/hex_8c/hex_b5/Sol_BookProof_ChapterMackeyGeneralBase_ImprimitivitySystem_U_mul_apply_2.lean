-- Prove2me | solution 2 for BookProof.ChapterMackeyGeneralBase.ImprimitivitySystem.U_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:53.373686+00:00
-- url     : https://prove2.me/submissions/34ffc602-5234-4006-af29-9dda874a0e1c

-- Generated from ChapterMackeyGeneralBase.lean — theorem BookProof.ChapterMackeyGeneralBase.ImprimitivitySystem.U_mul_apply
import Definitions.hex_67.hex_29.Def_ChapterOrthogonalSums
import Mathlib
import Definitions.hex_24.hex_d7.Def_ChapterMackeyGeneralBase
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity


open scoped InnerProductSpace


open BookProof.ChapterOrthogonalSums

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (S : BookProof.ChapterMackeyGeneralBase.ImprimitivitySystem G X E)
theorem solution (g h : G) (ψ : E) : S.U g (S.U h ψ) = S.U (g * h) ψ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
