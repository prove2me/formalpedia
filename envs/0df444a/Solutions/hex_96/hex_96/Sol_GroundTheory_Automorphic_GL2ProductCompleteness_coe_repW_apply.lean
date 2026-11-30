-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2ProductCompleteness.coe_repW_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:20.267273+00:00
-- url     : https://prove2.me/submissions/3a0b4b35-5722-4531-923f-f502c163c5dd

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2ProductCompleteness
set_option linter.unusedSectionVars false
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
variable {τ ι₁ ι₂ D}
variable {v : V}
namespace GroundTheory.Automorphic.GL2ProductCompleteness
theorem _root_.solution (hι₁ : Continuous ι₁) (v : V) (a : G₁) (w : orbitClosure τ ι₁ v) :
    ((repW τ ι₁ hι₁ v a w : orbitClosure τ ι₁ v) : V) = τ (ι₁ a) w := rfl
end GroundTheory.Automorphic.GL2ProductCompleteness
