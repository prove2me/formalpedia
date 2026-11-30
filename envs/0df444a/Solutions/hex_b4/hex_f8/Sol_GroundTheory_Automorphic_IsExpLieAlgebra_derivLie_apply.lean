-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:06:26.857837+00:00
-- url     : https://prove2.me/submissions/da562134-480b-4627-a24a-da50932c657f

import Mathlib
import Definitions.hex_60.hex_93.Def_GroundTheory_AutomorphicForms_GKModules_LieAlgebra
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (X : h.lieSubalgebra) : h.derivLie π X = h.derivEnd π (h.ofLie X) :=
  rfl
end GroundTheory.Automorphic.IsExpLieAlgebra
