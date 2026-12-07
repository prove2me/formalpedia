-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ProjTwist.ratio_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:58.384648+00:00
-- url     : https://prove2.me/submissions/237584fc-5bfa-4d15-9ca8-c682bd64fe50

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
theorem solution {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) (x : Proj.basicOpen 𝒜 u) :
    ((ratio 𝒜 hu hv).1 x).val = Localization.mk v ⟨u, x.2⟩ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
