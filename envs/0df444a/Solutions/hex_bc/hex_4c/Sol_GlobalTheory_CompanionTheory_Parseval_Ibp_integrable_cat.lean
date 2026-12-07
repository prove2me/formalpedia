-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.Ibp.integrable_cat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:49.796569+00:00
-- url     : https://prove2.me/submissions/d4d8cc12-4650-4361-a6b9-5226a7addda5

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
import Theorems.hex_3c.hex_bc.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_continuous_cat
import Theorems.hex_dc.hex_fa.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_norm_le_norm_cat
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR
namespace GlobalTheory.CompanionTheory.Parseval.Ibp
theorem _root_.solution (Φ : Sw) (A : M22) : Integrable (fun y : Fin 2 → ℝ => Φ (cat A y)) := by
  set C : ℝ := 2 ^ 3 * ((Finset.Iic ((3, 0) : ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ
  have hint : Integrable (fun y : Fin 2 → ℝ => C * (1 + ‖y‖) ^ (-(3 : ℝ))) :=
    (integrable_one_add_norm (by rw [Module.finrank_fin_fun]; norm_num)).const_mul C
  refine hint.mono' (Φ.continuous.comp (continuous_cat A)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3, 0)) (k := 3) (n := 0)
    le_rfl le_rfl Φ (cat A y)
  rw [norm_iteratedFDeriv_zero] at hb
  have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
  have hle : (1 + ‖y‖) ^ 3 ≤ (1 + ‖cat A y‖) ^ 3 := by
    have := norm_le_norm_cat A y
    gcongr
  have hb' : (1 + ‖y‖) ^ 3 * ‖Φ (cat A y)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hb
  have he : (1 + ‖y‖) ^ (-(3 : ℝ)) = ((1 + ‖y‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [he, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith
end GlobalTheory.CompanionTheory.Parseval.Ibp
