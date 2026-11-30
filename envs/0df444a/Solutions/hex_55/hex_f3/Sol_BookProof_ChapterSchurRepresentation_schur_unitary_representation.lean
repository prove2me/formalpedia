-- Prove2me | solution 1 for BookProof.ChapterSchurRepresentation.schur_unitary_representation
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:28:15.312984+00:00
-- url     : https://prove2.me/submissions/f0ed004d-0d33-46d6-8c54-6eec98b9eef8

-- Generated from ChapterSchurRepresentation.lean — solution of BookProof.ChapterSchurRepresentation.schur_unitary_representation
import Mathlib
import Definitions.hex_4e.hex_cf.Def_ChapterSchurRepresentation
import Theorems.hex_2b.hex_a2.Thm_BookProof_ChapterSchurRepresentation_repSystem_isNormal
import Theorems.hex_87.hex_88.Thm_BookProof_ChapterSchurIrreducible_commutant_scalar_of_irreducible
import Definitions.hex_28.hex_6d.Def_ChapterSchurIrreducible
import Definitions.hex_79.hex_42.Def_ChapterA
open BookProof.ChapterSchurRepresentation



open scoped ComplexConjugate InnerProductSpace


open BookProof.ChapterA BookProof.ChapterA.System BookProof.ChapterSchurIrreducible
open BookProof.ChapterA
open BookProof.ChapterA.System

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 1000000 in
theorem solution {G : Type*} [Group G] (U : G →* (V ≃ₗᵢ[ℂ] V))
    (hirr : (repSystem U).IsIrreducible) {S : V →L[ℂ] V}
    (hcomm : ∀ g : G, S * uCLM (U g) = uCLM (U g) * S) :
    ∃ c : ℂ, S = c • (1 : V →L[ℂ] V) :=
  commutant_scalar_of_irreducible (repSystem U) (repSystem_isNormal U) hirr
      (by rintro m ⟨g, rfl⟩; exact hcomm g)
