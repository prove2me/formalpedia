-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:04.880662+00:00
-- url     : https://prove2.me/submissions/40700f26-5841-4726-ad1d-cc8f4229aec2

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_4b.hex_d5.Def_GroundTheory_AutomorphicForms_GKModules_VectorKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (l : StrongDual ℂ E) (f : h.smoothFuns (F := E)) :
    ((h.dualComp l f : h.smoothFuns (F := ℂ)) : G → ℂ) = fun g => l ((f : G → E) g) := rfl
end GroundTheory.Automorphic.IsExpLieAlgebra
