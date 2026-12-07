-- Prove2me | solution 2 for BookProof.DirectSumEsa.subtype_comp_dsOpD
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:46.968077+00:00
-- url     : https://prove2.me/submissions/abb162b9-c62e-4c3d-a59a-25197ce68b04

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
