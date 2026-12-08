-- Prove2me | solution 3 for BookProof.ChapterGravityPolymomentum.vecMulVec_self_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:19.343486+00:00
-- url     : https://prove2.me/submissions/9ef58558-4e63-4815-b4ab-fb726384dd02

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
  | (try unfold vecMulVec; first | rfl | omega | ring | norm_num | simp_all | grind)
