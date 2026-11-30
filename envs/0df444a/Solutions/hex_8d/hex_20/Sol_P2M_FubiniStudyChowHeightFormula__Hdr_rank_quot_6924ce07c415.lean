-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:20.165452+00:00
-- url     : https://prove2.me/submissions/dd379d32-64a1-47cc-a85e-6f9d10296a5c

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge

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
namespace FubiniStudyChowHeightFormula₂.Hdr
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (F : Submodule R M) {m n : ℕ}
    (hM : IsVBRank R M (m + n)) (hF : IsSubbundle F m) (p : PrimeSpectrum R) :
    Module.rankAtStalk (M ⧸ F) p = n := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hF
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property F.mkQ LinearMap.id F.mkQ_surjective
  have hex : Function.Exact F.subtype F.mkQ := LinearMap.exact_subtype_mkQ F
  let e : M ≃ₗ[R] F × (M ⧸ F) := (hex.splitSurjectiveEquiv F.injective_subtype ⟨σ, hσ⟩).1
  have k := hM.2 p
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod, Pi.add_apply, h3] at k
  omega
end FubiniStudyChowHeightFormula₂.Hdr
