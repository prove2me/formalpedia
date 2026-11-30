-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Tope.Ident.dualT_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:05:51.243451+00:00
-- url     : https://prove2.me/submissions/6569946a-caef-4715-9118-cf9b7ccb61ba

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.Tope.Ident
theorem _root_.solution (E : KMod n) (T' : E.V →L[ℂ] E.V) (μ : Fin n → ℤ)
    (k : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ) (hk : k.1 = diagonal z) (ξ : E.V →L[ℂ] ℂ)
    (hξ : ξ ∈ wtDual E μ) :
    (dualT E (E.ρ k⁻¹ * T') : (E.V →L[ℂ] ℂ) →ₗ[ℂ] (E.V →L[ℂ] ℂ)) ξ =
      (∏ a, z a ^ μ a) • (dualT E T' : (E.V →L[ℂ] ℂ) →ₗ[ℂ] (E.V →L[ℂ] ℂ)) ξ := by
  change ξ ∘L (E.ρ k⁻¹ * T') = (∏ a, z a ^ μ a) • (ξ ∘L T')
  rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hξ k z hk, ContinuousLinearMap.smul_comp]
end GlobalTheory.CompanionTheory.RealCount.Tope.Ident
