-- Prove2me | solution 2 for GroundTheory.Automorphic.IsExpLieAlgebra.ofLie_toLie
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:16.347483+00:00
-- url     : https://prove2.me/submissions/f17f9c45-4955-4932-b617-62ee265e899d

import Mathlib
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
import Definitions.hex_76.hex_a8.Def_GroundTheory_AutomorphicForms_GKModules_ZKFinite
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
theorem solution (X : 𝔤) : h.ofLie (h.toLie X) = X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
