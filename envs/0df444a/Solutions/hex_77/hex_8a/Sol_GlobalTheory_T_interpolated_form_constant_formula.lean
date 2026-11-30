-- Prove2me | solution 1 for GlobalTheory.T.interpolated_form_constant_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:00.637301+00:00
-- url     : https://prove2.me/submissions/1db1ad5a-1c18-45c7-ba66-f5ed4728345e

import Mathlib
import Definitions.hex_0b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormula
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Theorems.hex_40.hex_a1.Thm_GlobalTheory_curvature_term_algebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : Type} [Fintype n] {P₀ P : Matrix n n ℂ} (σ : ℝ) {θ₀ θ θs : Matrix n n ℂ} {d ℓ Φ₀ Φ Φs D₀ D Ds : ℂ} {v : n → ℂ}, P₀.IsHermitian → P.IsHermitian → Φ₀ = form P₀ (θ₀ *ᵥ v) (θ₀ *ᵥ v) - D₀ → Φ = form P (θ *ᵥ v) (θ *ᵥ v) - D → Φs = form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) (θs *ᵥ v) (θs *ᵥ v) - Ds → Ds = ((1 - σ : ℝ) : ℂ) * D₀ + (σ : ℂ) * D + (form P v v - form P₀ v v) * ℓ + d * (form P v (θ *ᵥ v) - form P₀ v (θ₀ *ᵥ v)) + starRingEnd ℂ d * (form P (θ *ᵥ v) v - form P₀ (θ₀ *ᵥ v) v) → (∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) ((θs - θ₀) *ᵥ v) w = (σ : ℂ) * form P ((θ - θ₀) *ᵥ v) w + d * (form P v w - form P₀ v w)) → Φs = ((1 - σ : ℝ) : ℂ) * Φ₀ + (σ : ℂ) * Φ + ((form P₀ v v - form P v v) * ℓ - 2 * ((d * starRingEnd ℂ (form P ((θ - θ₀) *ᵥ v) v)).re : ℂ) + form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) ((θs - θ₀) *ᵥ v) ((θs - θ₀) *ᵥ v) - (σ : ℂ) * form P ((θ - θ₀) *ᵥ v) ((θ - θ₀) *ᵥ v)) := by
  first | exact @GlobalTheory.curvature_term_algebra | exact GlobalTheory.curvature_term_algebra | (intros; apply GlobalTheory.curvature_term_algebra <;> assumption)
end _root_.GlobalTheory.T
