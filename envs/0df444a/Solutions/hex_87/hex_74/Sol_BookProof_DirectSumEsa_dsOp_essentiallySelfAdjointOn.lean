-- Prove2me | solution 1 for BookProof.DirectSumEsa.dsOp_essentiallySelfAdjointOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T05:49:49.266003+00:00
-- url     : https://prove2.me/submissions/303db509-2212-458b-b1c4-08181d943944

-- Generated from ChapterDirectSumEsa.lean — solution of BookProof.DirectSumEsa.dsOp_essentiallySelfAdjointOn
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Theorems.hex_60.hex_c6.Thm_BookProof_DirectSumEsa_dsOp_deficiencyTrivialAt
open BookProof.DirectSumEsa



open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
variable {D : ∀ i, Submodule ℂ (G i)}

set_option maxHeartbeats 1000000 in
theorem solution (H : ∀ i, D i →ₗ[ℂ] G i)
    (h : ∀ i, EssentiallySelfAdjointOn (D i) (H i)) :
    EssentiallySelfAdjointOn (dsCore D) (dsOp H) :=
  ⟨dsOp_deficiencyTrivialAt H (fun i => (h i).1),
      dsOp_deficiencyTrivialAt H (fun i => (h i).2)⟩
