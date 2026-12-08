-- Prove2me | solution 3 for BookProof.ChapterGravityPolymomentum.spatialProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:34.764324+00:00
-- url     : https://prove2.me/submissions/5a6b4f96-8245-40a5-9ce4-ee188e3381ee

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold spatialProj; try unfold vecMulVec; try unfold lower; first | rfl | omega | ring | norm_num | simp_all | grind)
