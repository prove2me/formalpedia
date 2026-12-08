-- Prove2me | solution 3 for BookProof.ReducedEsa.mem_redDom_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:06.275888+00:00
-- url     : https://prove2.me/submissions/6dfcbcbd-486f-43a6-8204-85048b9b453c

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
