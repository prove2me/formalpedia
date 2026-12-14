-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2ProductCompleteness.coe_repW_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:31:23.799564+00:00
-- url     : https://prove2.me/submissions/4a35584e-ef38-4e2a-8537-61ea882b63fb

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
theorem solution (hι₁ : Continuous ι₁) (v : V) (a : G₁) (w : orbitClosure τ ι₁ v) :
    ((repW τ ι₁ hι₁ v a w : orbitClosure τ ι₁ v) : V) = τ (ι₁ a) w := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
