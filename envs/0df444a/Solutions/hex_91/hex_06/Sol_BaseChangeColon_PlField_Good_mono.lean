-- Prove2me | solution 1 for BaseChangeColon.PlField.Good.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:03.533298+00:00
-- url     : https://prove2.me/submissions/4a0af848-04d0-4e8d-89cf-6a1c9a93bb9c

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
import Theorems.hex_54.hex_b2.Thm_BaseChangeColon_PlField_chart_pow
import Theorems.hex_85.hex_e5.Thm_BaseChangeColon_PlField_weight_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V' : Ideal (MRing ι F'))
variable {V'}
namespace BaseChangeColon.PlField
namespace Good
theorem _root_.solution {n n' : ℕ} {c : ∀ k, ι k} {a : F'} (h : Good (F := F) V' n c a) (hn : n ≤ n') :
    Good (F := F) V' n' c a := by
  obtain ⟨G, hG, hV⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨G * (∏ k, X ⟨k, c k⟩) ^ r, ?_, ?_⟩
  · rw [chart_pow]
    exact IsWeightedHomogeneous.mul hG (isWeightedHomogeneous_monomial _ _ _ (weight_ex c r))
  · have h1 := V'.mul_mem_right ((∏ k, X ⟨k, c k⟩) ^ r) hV
    simp only [map_mul, map_pow, map_prod, map_X]
    convert h1 using 1
    ring
end Good
end BaseChangeColon.PlField
