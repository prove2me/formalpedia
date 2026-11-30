-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2ProductCompleteness.comb_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:12.976135+00:00
-- url     : https://prove2.me/submissions/da3a7606-29e5-47f7-8f34-382c69d64e11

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
theorem _root_.solution (a : G₁) (x : V) (f : G₁ →₀ ℂ) :
    comb τ ι₁ x (f.mapDomain (a * ·)) = τ (ι₁ a) (comb τ ι₁ x f) := by
  rw [comb_apply, comb_apply, Finsupp.sum_mapDomain_index
    (h := fun b (β : ℂ) => β • τ (ι₁ b) x) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [map_smul, map_mul, UnitaryRep.map_mul_apply]
end GroundTheory.Automorphic.GL2ProductCompleteness
