-- Prove2me | solution 1 for UnitaryProducts.Prose.isGreatest_inv_chord_phase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:46.299623+00:00
-- url     : https://prove2.me/submissions/64b0c1f2-1866-4b3c-aad0-3cd119a15009

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_a3.hex_91.Thm_UnitaryProducts_norm_inv_unit_chord_le
public import Theorems.hex_34.hex_8d.Thm_UnitaryProducts_norm_sq_unit_chord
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
theorem _root_.solution {w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun φ : ℝ ↦ ‖(1 + u • (Complex.exp ((φ : ℂ) * I) - 1))⁻¹‖) ''
      Icc (-w / 2) (w / 2))
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by
  have hc : -1 < Real.cos (w / 2) := by
    simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ w / 2) le_rfl (by linarith : w / 2 < π)
  have hre (φ : ℝ) : (Complex.exp ((φ : ℂ) * I)).re = Real.cos φ := by
    simp [Complex.exp_re]
  constructor
  · refine ⟨w / 2, ⟨by linarith, le_rfl⟩, ?_⟩
    have he := norm_sq_unit_chord (Complex.exp (((w / 2 : ℝ) : ℂ) * I))
      (Complex.norm_exp_ofReal_mul_I _) u
    rw [hre] at he
    have hn : ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ =
        Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))) := by
      rw [← he, Real.sqrt_sq (norm_nonneg _)]
    dsimp only
    rw [norm_inv, hn]
  · rintro _ ⟨φ, hφ, rfl⟩
    apply norm_inv_unit_chord_le (Complex.norm_exp_ofReal_mul_I φ) hc
      (Real.cos_le_one _) hu
    rw [hre]
    have ha : |φ| ≤ w / 2 := abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg φ) (by linarith : w / 2 ≤ π) ha
end UnitaryProducts.Prose
