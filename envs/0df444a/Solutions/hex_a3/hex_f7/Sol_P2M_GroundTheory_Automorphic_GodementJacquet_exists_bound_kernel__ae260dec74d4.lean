-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:00.696009+00:00
-- url     : https://prove2.me/submissions/260f0f30-d9a4-4d0b-9a86-64f0b4ec63d3

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Theorems.hex_ae.hex_21.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_comp_mul_left_matrix
import Theorems.hex_d3.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_inv_modulus_det_pow
import Theorems.hex_d5.hex_15.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_lintegral_lt_top
import Theorems.hex_73.hex_e9.Thm_GroundTheory_Automorphic_GodementJacquet_IsLeviSchwartz_exists_bound
import Theorems.hex_66.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_bound
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Φ Ψ' : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ)
    (hΨ' : IsSchwartzBruhat Ψ') (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ y : GL (Fin m) F,
      ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ ≤
        B * ENNReal.ofReal (min 1 (((LocalField.residueCard F : ℝ) ^ m) ^ ordDet y)) := by
  obtain ⟨BΦ, hBΦ0, hBΦ⟩ := hΦ.exists_bound
  obtain ⟨BΨ, hBΨ0, hBΨ⟩ := hΨ'.exists_bound
  set q : ℝ := (LocalField.residueCard F : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast LocalField.one_lt_residueCard (K := F)
  have hqm : 1 ≤ q ^ m := one_le_pow₀ hq.le
  set C₂ : ℝ≥0∞ := ENNReal.ofReal BΨ * ∫⁻ X, ‖Φ X‖ₑ ∂matrixMeasure (n := Fin m) μ₁
  set C₃ : ℝ≥0∞ := ENNReal.ofReal BΦ * ∫⁻ X, ‖Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁
  have hC₂ : C₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΦ.lintegral_lt_top μ₁).ne
  have hC₃ : C₃ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΨ'.lintegral_lt_top μ₁).ne
  refine ⟨max C₂ C₃, max_ne_top hC₂ hC₃, fun y => ?_⟩
  have h2 : ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ ≤
      C₂ * ENNReal.ofReal ((q ^ m) ^ ordDet y) := by
    calc _ ≤ ∫⁻ X, ENNReal.ofReal BΨ * ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X)‖ₑ
            ∂matrixMeasure (n := Fin m) μ₁ := by
          refine lintegral_mono fun X => ?_
          rw [enorm_mul, ← ofReal_norm (Ψ' X), mul_comm]
          gcongr
          exact hBΨ X
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_comp_mul_left_matrix μ₁ y (fun X => ‖Φ X‖ₑ), ← inv_modulus_det_pow,
            ENNReal.ofReal_coe_nnreal]
          ring
  have h3 : ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ ≤
      C₃ := by
    calc _ ≤ ∫⁻ X, ENNReal.ofReal BΦ * ‖Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ := by
          refine lintegral_mono fun X => ?_
          rw [enorm_mul, ← ofReal_norm (Φ _)]
          gcongr
          exact hBΦ _
      _ = C₃ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  by_cases h0 : (q ^ m) ^ ordDet y ≤ 1
  · rw [min_eq_right h0]
    exact h2.trans (by gcongr; exact le_max_left _ _)
  · push Not at h0
    rw [min_eq_left h0.le, ENNReal.ofReal_one, mul_one]
    exact h3.trans (le_max_right _ _)
end GroundTheory.Automorphic.GodementJacquet
