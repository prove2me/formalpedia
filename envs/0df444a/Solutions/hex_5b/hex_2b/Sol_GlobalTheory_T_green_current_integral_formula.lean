-- Prove2me | solution 1 for GlobalTheory.T.green_current_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:57:20.766129+00:00
-- url     : https://prove2.me/submissions/0caa1eb9-90c6-4a48-a557-b23a4e549e0b

import Mathlib
import Definitions.hex_34.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GreenCurrentIntegralFormula
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_fe.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GreenCurrentIntegralFormulaStatement
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ptsIntegral_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PtsIntegrableStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (W : Ideal (MRing ι)) (n : ℕ) (L : Fin n → HermLine ι) (t : (F →+* ℂ) → ℝ) (u : ((Σ k, ι k) → ℂ) → ℝ) (χ : (F →+* ℂ) → ((Σ k, ι k) → ℂ) → ℝ), OverInt y φ → mCoordIdeal y ≤ W → IsArithVar W (n + 1) → (∀ j, IsSmoothHerm (L j)) → (∀ σ z, PtOver y φ σ z → u z = t σ) → (∀ σ, IsPlaceWeight y φ (Set.indicator {σ} 1) (χ σ)) → ptsIntegral W (pot L) u = ∑ σ : F →+* ℂ, t σ * ptsIntegral W (pot L) (χ σ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.ptsIntegral_place | exact GlobalTheory.CompanionTheory.Ar.Flat.ptsIntegral_place | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.ptsIntegral_place <;> assumption)
end _root_.GlobalTheory.T
