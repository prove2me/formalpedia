-- Prove2me | solution 1 for GlobalTheory.T.star_integral_values_polyhedral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:56:13.735612+00:00
-- url     : https://prove2.me/submissions/16ca4124-a7e4-46c2-8f58-8e9d7a1bb653

import Mathlib
import Definitions.hex_7f.hex_9f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarIntegralValuesPolyhedral
import Definitions.hex_c5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyFanOfStarSubdivisionCells
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_5f.hex_a9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarIntegralValuesPolyhedralStatement
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarPolyhedralFan_isPolyFan_star
import Theorems.hex_ad.hex_85.Thm_GlobalTheory_PolFan_StarFan_isPolyFan_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ w ψ' : InvFun O), IsPolyFan bar q ψ → IsCentreSet bar q ψ w → IsStarOf bar q ψ w ψ' → (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, ψ'.evalZ β = n) → (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → β ≠ 0 → 0 < ψ'.evalZ β) → IsPolyFan bar q ψ' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.StarPolyhedralFan.isPolyFan_star | exact GlobalTheory.CompanionTheory.Ar.Fan.StarPolyhedralFan.isPolyFan_star | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.StarPolyhedralFan.isPolyFan_star <;> assumption)
end _root_.GlobalTheory.T
