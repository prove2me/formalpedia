-- Prove2me | solution 2 for BookProof.ChapterGravityPolymomentum.spatialProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:26.002612+00:00
-- url     : https://prove2.me/submissions/3d4ab233-059a-4040-9f92-2603030a9c52

-- Generated from ChapterGravityPolymomentum.lean — theorem BookProof.ChapterGravityPolymomentum.spatialProj_eq
import Mathlib
import Definitions.hex_78.hex_a9.Def_ChapterGravityPolymomentum
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityPolymomentum



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
theorem solution (v : Fin 4 → ℝ) : spatialProj v = 1 + vecMulVec v (lower v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
