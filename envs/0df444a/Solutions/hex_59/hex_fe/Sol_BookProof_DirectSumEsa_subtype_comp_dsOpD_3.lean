-- Prove2me | solution 3 for BookProof.DirectSumEsa.subtype_comp_dsOpD
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:21.76295+00:00
-- url     : https://prove2.me/submissions/8c3a92f7-5d11-4b9f-8f47-4a5cadf2f4eb

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.subtype_comp_dsOpD
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution (A : ∀ i, D i →ₗ[ℂ] D i) :
    (dsCore D).subtype.comp (dsOpD A) = dsOp (fun i => (D i).subtype.comp (A i)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dsCore; try unfold subtype.comp; try unfold dsOpD; first | rfl | ring | abel | norm_num | simp_all | grind)
