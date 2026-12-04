-- Prove2me | solution 1 for GlobalTheory.CommonPoint.exists_common_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:12:09.692642+00:00
-- url     : https://prove2.me/submissions/b7165f8f-7576-49ba-9b19-aac52e1e2081

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainTensorComplex
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueToComplexOfRationalResidueStatement
import Definitions.hex_2f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalModelAtComplexPointStatement
import Definitions.hex_0d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDominatingVarietyPointNoTrBasis
import Theorems.hex_3b.hex_ef.Thm_GlobalTheory_CommonPoint_trBasis_of_isLocModel
import Theorems.hex_f9.hex_46.Thm_GlobalTheory_CommonPoint_exists_common_dominating_varietyPoint_noTrBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CommonPoint
namespace GlobalTheory.CommonPoint
theorem _root_.solution : ∀ {κ : Type} [Field κ] [Algebra ℂ κ] (c : ℕ) (O : Fin c → Subring κ),
  (∀ i, IsLocModel (algebraMap ℂ κ) (O i) ∧ RatRes (algebraMap ℂ κ) (O i)) → (∃ (k : ℕ) (z : Fin k → κ), TrBasis (algebraMap ℂ κ) z) →
  ∃ (κ' : Type) (_ : Field κ') (_ : Algebra ℂ κ') (ρ : Fin c → (κ →ₐ[ℂ] κ')) (O' : Subring κ'),
    IsLocModel (algebraMap ℂ κ') O' ∧ RatRes (algebraMap ℂ κ') O' ∧ (∀ i, Dominates (ρ i).toRingHom O' (O i)) ∧
    ∃ (k' : ℕ) (z' : Fin k' → κ'), TrBasis (algebraMap ℂ κ') z' := by
  intro κ _ _ c O hO _
  obtain ⟨κ', _, _, ρ, O', h1, h2, h3⟩ := exists_common_dominating_varietyPoint_noTrBasis c O hO
  exact ⟨κ', inferInstance, inferInstance, ρ, O', h1, h2, h3, trBasis_of_isLocModel h1⟩
end GlobalTheory.CommonPoint
