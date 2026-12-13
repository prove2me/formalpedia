-- Prove2me | solution 2 for GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:38.182107+00:00
-- url     : https://prove2.me/submissions/01d47c51-b9dd-4247-9d10-c7428bea6344

import Mathlib
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open NormedSpace Set Filter Topology
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem solution (a : G) (f : h.smoothFuns (F := F)) :
    ((h.rightTranslateEnd a f : h.smoothFuns (F := F)) : G → F) = rightTranslate a f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rightTranslate; first | rfl | simp_all | ring | omega | grind | aesop)
