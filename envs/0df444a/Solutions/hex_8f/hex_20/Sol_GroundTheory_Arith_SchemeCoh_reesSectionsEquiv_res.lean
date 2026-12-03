-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesSectionsEquiv_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:47:26.893165+00:00
-- url     : https://prove2.me/submissions/8a0401f8-ad42-4026-94fe-ce5fab62a86a

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Theorems.hex_ff.hex_87.Thm_GroundTheory_Arith_SchemeCoh_app_resF
import Theorems.hex_c9.hex_9c.Thm_P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_f8.hex_58.Thm_GroundTheory_Arith_SchemeCoh_reesSectionsEquiv_apply
import Theorems.hex_a4.hex_98.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db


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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
variable (hF : IsCoherent F) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (x : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    (reesSectionsEquiv I hF hV' (resF _ (Scheme.Hom.preimage_mono _ hle) x) :
      PolynomialModule A Γ(F, V')) =
      PolynomialModule.map A (resFA F hle) (reesSectionsEquiv I hF hV x : PolynomialModule A Γ(F, V)) := by
  obtain ⟨y, rfl⟩ := surjective_reesSheafπ_app hF (hV.preimage (reesPr I X)) x
  rw [← app_resF, reesSectionsEquiv_apply, reesSectionsEquiv_apply, reesSectionsMap_π,
    reesSectionsMap_π]
  apply PolynomialModule.coeff_injective
  ext n
  exact theta₁_res_coeff hle hF hV hV' y n
end GroundTheory.Arith.SchemeCoh
