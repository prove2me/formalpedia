-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjTwist.ratio_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:41:43.393935+00:00
-- url     : https://prove2.me/submissions/16f53cc9-5cfc-460f-96f5-6c3a532b0b7d

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_apply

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
namespace GroundTheory.Arith.SchemeCoh.ProjTwist
theorem _root_.solution {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) (x : Proj.basicOpen 𝒜 u) :
    ((ratio 𝒜 hu hv).1 x).val = Localization.mk v ⟨u, x.2⟩ := by
  rw [ratio_apply, HomogeneousLocalization.val_mk]
end GroundTheory.Arith.SchemeCoh.ProjTwist
