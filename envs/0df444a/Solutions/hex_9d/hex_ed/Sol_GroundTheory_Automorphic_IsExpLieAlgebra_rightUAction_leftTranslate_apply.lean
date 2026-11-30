-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.rightUAction_leftTranslate_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T04:44:26.771718+00:00
-- url     : https://prove2.me/submissions/4cb9acc4-4952-4e7d-aec3-6425af8d0726

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Theorems.hex_17.hex_05.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction_mul_leftTranslateEnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (u : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra)
    (a : G) (f : h.smoothFuns (F := F)) (g : G) :
    (h.rightUAction u (h.leftTranslateEnd a f) : G → F) g = (h.rightUAction u f : G → F) (a * g) :=
  congrArg (fun T : Module.End ℂ (h.smoothFuns (F := F)) => (T f : G → F) g)
    (h.rightUAction_mul_leftTranslateEnd a u)
end GroundTheory.Automorphic.IsExpLieAlgebra
