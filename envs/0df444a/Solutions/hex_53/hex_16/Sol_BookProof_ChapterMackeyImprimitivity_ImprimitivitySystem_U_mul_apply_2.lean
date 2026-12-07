-- Prove2me | solution 2 for BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:53.257823+00:00
-- url     : https://prove2.me/submissions/77564b47-5ef3-4be4-8b9c-ca32a2c74d67

-- Generated from ChapterMackeyImprimitivity.lean — theorem BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_mul_apply
import Mathlib
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity


open scoped InnerProductSpace
open Finset


variable {G : Type*} [Group G] {X : Type*} [Fintype X] [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (S : ImprimitivitySystem G X E)
theorem solution (g h : G) (ψ : E) : S.U g (S.U h ψ) = S.U (g * h) ψ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
