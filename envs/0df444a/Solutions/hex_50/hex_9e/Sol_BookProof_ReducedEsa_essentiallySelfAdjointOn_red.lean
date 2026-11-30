-- Prove2me | solution 1 for BookProof.ReducedEsa.essentiallySelfAdjointOn_red
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T08:46:25.64441+00:00
-- url     : https://prove2.me/submissions/95000977-1fa2-490f-a94e-6d7af3f5daa2

-- Generated from ChapterReducingSubspaceEsa.lean — solution of BookProof.ReducedEsa.essentiallySelfAdjointOn_red
import Mathlib
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Theorems.hex_f0.hex_32.Thm_BookProof_ReducedEsa_deficiencyTrivialAt_red
open BookProof.ReducedEsa




open BookProof.FarisLavine BookProof.GraphCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {P : F →ₗ[ℂ] F}
variable {D : Submodule ℂ F}
variable (T : D →ₗ[ℂ] F)
variable {T}
variable (T) in

set_option maxHeartbeats 1000000 in
theorem solution (hP : IsReducingProjection P) {hPD : ∀ x ∈ D, P x ∈ D}
    (hC : Commutes T hPD) (hesa : EssentiallySelfAdjointOn D T) :
    EssentiallySelfAdjointOn (redDom P D) (redOp T hP hC) := ⟨deficiencyTrivialAt_red hP hC hesa.1, deficiencyTrivialAt_red hP hC hesa.2⟩
