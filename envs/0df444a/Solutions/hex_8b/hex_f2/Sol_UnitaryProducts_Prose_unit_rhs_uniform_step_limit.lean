-- Prove2me | solution 1 for UnitaryProducts.Prose.unit_rhs_uniform_step_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:45.562393+00:00
-- url     : https://prove2.me/submissions/f16ad3fa-93ca-4f6a-bf35-4dec3a6c96a0

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_3f.hex_fc.Thm_UnitaryProducts_Prose_unit_rhs_le_step_polynomial
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {A B h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    ∀ ε > 0, ∃ δ > 0, ∀ T N : ℝ, 0 < T → 2 ≤ N → T / N < δ →
      T / N ^ 2 * (A * h + B * T * h ^ 2 / N) < ε := by
  intro ε hε
  let K := A * h + B * h ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), ?_⟩
  intro T N hT hN hδ
  have hNp : 0 < N := by linarith
  have hd0 : 0 < T / N := div_pos hT hNp
  have hd1 : T / N < 1 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hdε : T / N < ε / K := lt_of_lt_of_le hδ (min_le_right _ _)
  have hdε' : K * (T / N) < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hK).mp hdε
  have hs : (T / N) ^ 2 ≤ T / N := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hd1.le hd0.le
  have hpow := mul_le_mul_of_nonneg_left hs (mul_nonneg hB (sq_nonneg h))
  have he := unit_rhs_le_step_polynomial hT hN hA hB hh
  dsimp [K] at hdε'
  linarith
end UnitaryProducts.Prose
