-- Prove2me | solution 1 for GlobalTheory.HCXi.ConeZero.exists_coneMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:41:25.34571+00:00
-- url     : https://prove2.me/submissions/a95e7175-0a9e-43f2-a61b-5c6cb50442bf

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_67.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralGaussianHyperboloidFiberStatement
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Theorems.hex_5c.hex_f6.Thm_GlobalTheory_HCXi_ConeZero_continuous_sqLen
import Theorems.hex_b9.hex_65.Thm_GlobalTheory_HCXi_ConeZero_continuous_param
import Theorems.hex_1c.hex_75.Thm_GlobalTheory_HCXi_ConeZero_lintegral_cone
import Theorems.hex_36.hex_0e.Thm_GlobalTheory_HCXi_ConeZero_lintegral_scale
import Theorems.hex_10.hex_23.Thm_GlobalTheory_HCXi_ConeZero_gauss_ne_top
import Theorems.hex_11.hex_a4.Thm_GlobalTheory_HCXi_ConeZero_gauss_ne_zero
import Theorems.hex_df.hex_48.Thm_GlobalTheory_HCXi_ConeZero_ae_cone
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_HCXi_ConeZero_Hpk_zero
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_HCXi_ConeSlice_continuous_sqLen
import Theorems.hex_76.hex_a8.Thm_GlobalTheory_T_lintegral_gaussian_hyperboloid_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.ConeZero
namespace GlobalTheory.HCXi.ConeZero
theorem _root_.solution : ∀ k : ℕ, 1 ≤ k → ∃ m : Measure (Fin (2 * 0 + k + 1) → ℂ), SFinite m ∧ (∀ᵐ v ∂m, v ≠ 0 ∧ herm (Hpk k 0) v v = 0) ∧ (∀ s : ℝ, 0 < s → ∀ f : ℝ → ℝ≥0∞, Measurable f → (∫⁻ v, f (s * sqLen v) ∂m) = ENNReal.ofReal (s ^ (-((2 * 0 + k : ℕ) : ℝ))) * ∫⁻ v, f (sqLen v) ∂m) ∧ (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ 0 ∧ (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ ∞ ∧ ∀ g ∈ GV k 0, (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen (g *ᵥ v))) ∂m) = ∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m := by
  intro k hk
  have hG : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) := by fun_prop
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    simpa using Real.pi_pos
  refine ⟨coneMeasure (2 * 0 + k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coneMeasure; infer_instance
  · rw [Hpk_zero]; exact ae_cone _ (by omega)
  · intro s hs f hf
    rw [lintegral_cone _ (fun t => f (s * t)) (hf.comp (measurable_const_mul s)),
      lintegral_cone _ f hf, ← mul_assoc,
      ← lintegral_scale _ s hs (fun t => f (2 * t)) (hf.comp (measurable_const_mul 2))]
    simp only [mul_left_comm s 2]
  · rw [lintegral_cone _ _ hG]
    exact mul_ne_zero (gauss_ne_zero _) hpi
  · rw [lintegral_cone _ _ hG]
    exact ENNReal.mul_ne_top (gauss_ne_top _) ENNReal.ofReal_ne_top
  · intro g hg
    have hg' : gᴴ * Hpk k 0 * g = Hpk k 0 := hg
    rw [Hpk_zero] at hg'
    have h := GlobalTheory.T.lintegral_gaussian_hyperboloid_fiber (2 * 0 + k) g hg' 0 le_rfl
    have hs := (continuous_sqLen (2 * 0 + k + 1)).measurable
    have hm : Measurable fun v : Fin (2 * 0 + k + 1) → ℂ => g *ᵥ v :=
      (continuous_const.matrix_mulVec continuous_id).measurable
    rw [coneMeasure, lintegral_map (f := fun v => ENNReal.ofReal (Real.exp (-sqLen (g *ᵥ v)))) (hG.comp (hs.comp hm)) (continuous_param _).measurable,
      lintegral_map (f := fun v => ENNReal.ofReal (Real.exp (-sqLen v))) (hG.comp hs) (continuous_param _).measurable]
    exact h
end GlobalTheory.HCXi.ConeZero
