-- Prove2me | solution 1 for GlobalTheory.T.valuation_coords_complex_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:20.240737+00:00
-- url     : https://prove2.me/submissions/ee8b4dd2-c316-4a62-980e-ce95c717ad1e

import Mathlib
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_8e.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPointStatement
import Theorems.hex_4a.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_exists_locRing_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ), w ∈ Small.ptsOver ℂ (mCoordIdeal y) → ∃ (W : Subring Ω) (φ : W →+* ℂ), (∀ a : W, φ a ≠ 0 → IsUnit a) ∧ (∀ (k : K) (c e : ι k), w ⟨k, c⟩ ≠ 0 → ∃ h : y ⟨k, e⟩ / y ⟨k, c⟩ ∈ W, φ ⟨_, h⟩ * w ⟨k, c⟩ = w ⟨k, e⟩) ∧ ∀ (a : K → ℤ) (s : Ω) (v : ℂ) (C : ∀ k, ι k), Small.HasVal y a s w v → (∀ k, w ⟨k, C k⟩ ≠ 0) → ∃ h : s * ∏ k, y ⟨k, C k⟩ ^ (-a k) ∈ W, φ ⟨_, h⟩ * ∏ k, w ⟨k, C k⟩ ^ a k = v := by
  first | exact @GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val | exact GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val | (intros; apply GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val <;> assumption)
end _root_.GlobalTheory.T
