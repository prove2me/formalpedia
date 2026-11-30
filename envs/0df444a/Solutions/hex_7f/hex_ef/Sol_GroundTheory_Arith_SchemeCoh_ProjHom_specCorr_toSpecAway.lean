-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.specCorr_toSpecAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:21.958821+00:00
-- url     : https://prove2.me/submissions/62c03fa6-063a-4ce9-8e5a-78ec15880abf

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Theorems.hex_96.hex_39.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_specCorr_comp
import Theorems.hex_0b.hex_f3.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_toSpecAway_SpecMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh.ProjHom
theorem _root_.solution (x : Γ(X, ⊤)) :
    CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)) ≫ (Scheme.ΓSpecIso _).inv ≫
      (toSpecAway x).appTop = (X.basicOpen x).ι.appTop := by
  rw [← specCorr_comp, toSpecAway_SpecMap, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  exact Iso.inv_hom_id_assoc _ _
end GroundTheory.Arith.SchemeCoh.ProjHom
