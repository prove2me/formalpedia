-- Prove2me | solution 2 for BookProof.ReducedEsa.mem_redDom_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:19.843872+00:00
-- url     : https://prove2.me/submissions/d43d687a-1dfd-4000-8650-85b93fafa8dc

-- Generated from ChapterReducingSubspaceEsa.lean — theorem BookProof.ReducedEsa.mem_redDom_iff
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
open BookProof.ReducedEsa



open BookProof.FarisLavine BookProof.GraphCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {P : F →ₗ[ℂ] F}
variable {D : Submodule ℂ F}
theorem solution {x : sector P} : x ∈ redDom P D ↔ (x : F) ∈ D := by 
  exact Iff.rfl
