-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Hdr_isPullForm_of_isPull1_57e9c93c34d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:08:03.680606+00:00
-- url     : https://prove2.me/submissions/b53b4318-da00-4f65-96b0-b53e2dfc63ef

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
import Theorems.hex_2d.hex_86.Thm_GlobalTheory_CechDR_exists_cob_of_pair
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_CechDR_ofForm_eq_zero
import Theorems.hex_dc.hex_3a.Thm_GlobalTheory_CechDR_pullHyp1_ofForm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Hdr
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
namespace FubiniStudyChowHeightFormula₂.Hdr
theorem _root_.solution {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {σ : R →+* R'} {φ : X' ⟶ X}
    (h : φ ≫ s = s' ≫ spMap σ) (hcl : ClosedForm s' = ⊤) (hinj : Function.Injective (clForm s'))
    (ω : ClosedForm s) (ω' : ClosedForm s') (e : IsPull1 h (clForm s ω) (clForm s' ω')) :
    IsPullForm h ω.1 ω'.1 := by
  unfold IsPull1 at e
  rw [pullHyp1_ofForm, pullHyp1_ofForm, ← sub_eq_zero, ← map_sub, ofForm_eq_zero] at e
  obtain ⟨g, hg, hD⟩ := e
  obtain ⟨G, hG, hGp⟩ := exists_cob_of_pair φ s' 0 (fun p ↦ g (op p)) fun p q hqp ↦
    (sub_eq_zero.2 (hg (homOfLE hqp).op)).symm
  have hc : ∀ ⦃T T' : AffOp X'⦄ (a : T ⟶ T'), G T' = mp (OAff s') a (G T) := fun T T' a ↦
    sub_eq_zero.1 (congrFun (congrFun (congrFun hG T) T') a)
  let η : ClosedForm s' := ⟨⟨fun T ↦ D R' _ (G T), fun T T' a ↦ by
    change D R' _ (G T') = p1 _ a (D R' _ (G T))
    rw [p1_D, hc a]⟩, by rw [hcl]; trivial⟩
  have h0 : η = 0 := hinj ((ofForm_eq_zero.2 ⟨G, hc, fun _ ↦ rfl⟩).trans (map_zero _).symm)
  have h1 : ∀ T, D R' _ (G T) = 0 := fun T ↦ congrArg (fun z : ClosedForm s' ↦ z.1.1 T) h0
  have h2 : ∀ p : Pair φ, G (op p.1.1) = g (op p) := fun p ↦
    (hc (homOfLE (le_refl p.1.1)).op).trans ((hGp p.1.1 p le_rfl).trans (sub_zero _))
  refine Subtype.ext (funext fun p ↦ sub_eq_zero.1 ?_)
  refine (hD p).symm.trans ?_
  have h3 := h1 (op p.unop.1.1)
  rw [h2] at h3
  exact h3
end FubiniStudyChowHeightFormula₂.Hdr
