-- Prove2me | solution 1 for GlobalTheory.valuation_le_one_of_isIntegral_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:10:24.89986+00:00
-- url     : https://prove2.me/submissions/6f715ce0-445b-49a9-bd62-338d1cd14975

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_e4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeValuationCenterStatement
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOverStatement
import Definitions.hex_ab.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationCenterStatement
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominated
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (A B k : Type) [CommRing A] [CommRing B] [Algebra A B] [Field k] (φ : B →+* k) (V : ValuationSubring k) (C : Subalgebra A B), (∀ c ∈ C, V.valuation (φ c) ≤ 1) → ∀ x : B, IsIntegral C x → V.valuation (φ x) ≤ 1 := by
  intro A B k _ _ _ _ φ V C hC x hx
  let ψ : C →+* V := (φ.comp C.val.toRingHom).codRestrict V.toSubring (fun c => (V.valuation_le_one_iff _).mp (hC c c.2))
  have h := IsIntegral.map_of_comp_eq ψ φ (by ext c; rfl) hx
  have h2 : φ x ∈ V := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← hy]; exact y.2
  exact (V.valuation_le_one_iff _).mpr h2
end GlobalTheory
