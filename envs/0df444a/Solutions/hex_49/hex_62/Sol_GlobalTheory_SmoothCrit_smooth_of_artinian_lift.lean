-- Prove2me | solution 1 for GlobalTheory.SmoothCrit.smooth_of_artinian_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:20.722528+00:00
-- url     : https://prove2.me/submissions/3094ba38-1028-4c62-a73a-64c7383e7e53

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfDefectZero
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveCotangentComplexBaseChangeOfFormsExtendStatement
import Definitions.hex_18.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingKernelFormOfLiftingStatement
import Definitions.hex_bc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRingHomAffineOpenOfArtinianSchemeLiftStatement
import Definitions.hex_f6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfArtinianSquareZeroLiftingNoetherianBase
import Theorems.hex_88.hex_f9.Thm_GlobalTheory_SmoothCrit_smooth_of_lift
import Theorems.hex_f3.hex_d8.Thm_GlobalTheory_T_lift_ringHom_affine_open_of_artinian_scheme_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SmoothCrit
namespace GlobalTheory.SmoothCrit
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (X : Scheme.{0}) (s : X ⟶ Sp B), LocallyOfFiniteType s → (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (t : Sp C ⟶ Sp B) (x₀ : Sp C₀ ⟶ X), x₀ ≫ s = spMap π ≫ t → ∃ x : Sp C ⟶ X, spMap π ≫ x = x₀ ∧ x ≫ s = t) → Smooth s := by
  intro B _ _ X s hs H
  constructor
  intro U hU V hV e
  haveI : IsNoetherianRing Γ(Sp B, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact smooth_of_lift _ _ _ (HasRingHomProperty.appLE @LocallyOfFiniteType s hs ⟨U, hU⟩ ⟨V, hV⟩ e) (GlobalTheory.T.lift_ringHom_affine_open_of_artinian_scheme_lift B X s H U hU V hV e)
end GlobalTheory.SmoothCrit
