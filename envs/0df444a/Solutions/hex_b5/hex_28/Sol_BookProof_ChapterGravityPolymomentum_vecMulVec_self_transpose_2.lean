-- Prove2me | solution 2 for BookProof.ChapterGravityPolymomentum.vecMulVec_self_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:54.944227+00:00
-- url     : https://prove2.me/submissions/f57bb408-e8da-44a1-8c37-f5d413c3c6bb

-- Generated from ChapterGravityPolymomentum.lean — theorem BookProof.ChapterGravityPolymomentum.vecMulVec_self_transpose
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
import Mathlib
import Definitions.hex_78.hex_a9.Def_ChapterGravityPolymomentum
open BookProof.ChapterGravityPolymomentum



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
theorem solution (v : Fin 4 → ℝ) :
    (vecMulVec v v)ᵀ = vecMulVec v v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
