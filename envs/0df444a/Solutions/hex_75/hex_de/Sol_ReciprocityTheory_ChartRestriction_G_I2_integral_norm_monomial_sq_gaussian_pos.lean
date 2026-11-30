-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.integral_norm_monomial_sq_gaussian_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T13:38:34.083808+00:00
-- url     : https://prove2.me/submissions/2d23b6cc-24cc-463f-a3f0-38212efa690f

import Mathlib
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Theorems.hex_f7.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_I2_fa1Mono_eq
import Theorems.hex_98.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_I2_fa1Mono_continuous
import Theorems.hex_f8.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_I2_integrable_norm_monomial_sq_gaussian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {g : ℕ} (α : Fin g →₀ ℕ) :
    0 < ∫ z : EuclideanSpace ℂ (Fin g), ‖monomialOfMultiindex α z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  set f : EuclideanSpace ℂ (Fin g) → ℝ := fun z => ‖monomialOfMultiindex α z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) with hf
  have hcont : Continuous f :=
    ((fa1Mono_continuous α).norm.pow 2).mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hint : Integrable f := by
    have := integrable_norm_monomial_sq_gaussian α one_pos
    simpa [neg_one_mul] using this
  have hnn : 0 ≤ f := fun z => by
    simp only [Pi.zero_apply, hf]
    positivity
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  let z₀ : EuclideanSpace ℂ (Fin g) := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have hz₁ : monomialOfMultiindex α z₀ = 1 := by
    rw [fa1Mono_eq]
    simp [z₀]
  have hz₀ : f z₀ ≠ 0 := by
    simp only [hf, hz₁, norm_one, one_pow, one_mul]
    exact (Real.exp_pos _).ne'
  exact hcont.isOpen_support.measure_pos _ ⟨z₀, hz₀⟩
end ReciprocityTheory.ChartRestriction.G.I2
