-- Prove2me | solution 1 for BookProof.NavierStokesFlow.restrictToTop_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:45.350562+00:00
-- url     : https://prove2.me/submissions/94c8b56f-0074-4ae1-91f6-06af624a95f2

-- Generated from ChapterNavierStokesFlow.lean — theorem BookProof.NavierStokesFlow.restrictToTop_apply
import Mathlib
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.NavierStokesFlow


open scoped BigOperators Matrix Kronecker ComplexOrder TensorProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution (H : F →ₗ[ℂ] F) (v : (⊤ : Submodule ℂ F)) :
    (restrictToTop H v : F) = H (v : F) := by 
  rfl
