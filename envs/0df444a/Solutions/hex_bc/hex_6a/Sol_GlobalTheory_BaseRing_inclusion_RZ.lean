-- Prove2me | solution 1 for GlobalTheory.BaseRing.inclusion_RZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:42.603476+00:00
-- url     : https://prove2.me/submissions/d9f4c49c-a1d8-413d-8cde-1e15791c741c

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_BaseRing_etale_RZ
import Theorems.hex_bc.hex_5d.Thm_GlobalTheory_BaseRing_isIntegrallyClosed_RZ
import Theorems.hex_f5.hex_0c.Thm_GlobalTheory_BaseRing_spMap_finite_etale
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_BaseRing_spMap_away
import Theorems.hex_ed.hex_9b.Thm_GlobalTheory_BaseRing_isInc_inclusion
import Theorems.hex_d4.hex_da.Thm_GlobalTheory_BaseRing_eq_inclusion
import Theorems.hex_2a.hex_13.Thm_GlobalTheory_BaseRing_away_RZ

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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.BaseRing
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' A A' e : ℕ), 0 < S' → 0 < A' → S ∣ S' → A ∣ A' → (∃ b : RZ H S A →+* RZ H S' A', IsInc (RZ H S A).subtype (RZ H S' A').subtype b) ∧ ∀ b : RZ H S A →+* RZ H S' A', IsInc (RZ H S A).subtype (RZ H S' A').subtype b → (S = S' → A' ∣ S ^ e → IsFinite (spMap b) ∧ Etale (spMap b) ∧ Surjective (spMap b)) ∧ (A = A' → IsOpenImmersion (spMap b) ∧ ∀ x : Sp (RZ H S A), x ∈ Set.range (spMap b) ↔ (S' : RZ H S A) ∉ x.asIdeal) := by
  intro E _ _ _ H S S' A A' e hS' hA' hS hA
  have hle := RZ_le H hS' hA' hS hA
  refine ⟨⟨Subring.inclusion hle, isInc_inclusion hle⟩, fun b hb => ?_⟩
  rw [eq_inclusion hle hb]
  refine ⟨?_, ?_⟩
  · rintro rfl he
    have := isIntegrallyClosed_RZ H hS' (Nat.pos_of_dvd_of_pos hA hA') (hA.trans he)
    exact spMap_finite_etale _ (Subring.inclusion_injective _) (etale_RZ H hS' hA' hA he)
  · rintro rfl
    exact spMap_away _ _ (away_RZ H hS' hle)
end GlobalTheory.BaseRing
