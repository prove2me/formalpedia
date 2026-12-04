-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.HasGrowth.of_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:52.323727+00:00
-- url     : https://prove2.me/submissions/42bdef0a-c094-46c2-afde-7de3bdc7328d

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
namespace HasGrowth
theorem _root_.solution [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)]
    {φ ψ : AdelicGLn.AdelicGL K n → ℂ} {N : ℕ}
    (hφ : HasGrowth φ N) (μ : Measure (archGroup K n)) [μ.IsHaarMeasure]
    {D : archGroup K n → ℂ} (hD : Continuous D) (hDc : HasCompactSupport D)
    (hψ : ∀ g, ψ g = ∫ y, φ (g * infEmb K n y) * D y ∂μ) : HasGrowth ψ N := by
  obtain ⟨C, hC⟩ := hφ
  obtain ⟨M, hM⟩ := exists_height_infEmb_le (K := K) (n := n) hDc.isCompact
  set M' := max M 1
  have hc0 : 0 ≤ heightConst K n := le_trans zero_le_one one_le_heightConst
  refine ⟨|C| * (heightConst K n * M') ^ N * ∫ y, ‖D y‖ ∂μ, fun g => ?_⟩
  rw [hψ]
  have hb : ∀ y, ‖φ (g * infEmb K n y) * D y‖ ≤
      |C| * (heightConst K n * M') ^ N * height g ^ N * ‖D y‖ := by
    intro y
    by_cases hy : y ∈ tsupport D
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hhg := height_pos g
      calc ‖φ (g * infEmb K n y)‖ ≤ C * height (g * infEmb K n y) ^ N := hC _
        _ ≤ |C| * height (g * infEmb K n y) ^ N :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (height_pos _).le _)
        _ ≤ |C| * (heightConst K n * height g * M') ^ N := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos _).le ?_ _) (abs_nonneg _)
            calc height (g * infEmb K n y)
                ≤ heightConst K n * height g * height (infEmb K n y) := height_mul_le _ _
              _ ≤ heightConst K n * height g * M' :=
                  mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left _ _))
                    (mul_nonneg hc0 hhg.le)
        _ = |C| * (heightConst K n * M') ^ N * height g ^ N := by ring
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero, mul_zero]
  have hint : Integrable (fun y => ‖D y‖) μ := hD.norm.integrable_of_hasCompactSupport hDc.norm
  calc ‖∫ y, φ (g * infEmb K n y) * D y ∂μ‖
      ≤ ∫ y, |C| * (heightConst K n * M') ^ N * height g ^ N * ‖D y‖ ∂μ :=
        norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall hb)
    _ = |C| * (heightConst K n * M') ^ N * (∫ y, ‖D y‖ ∂μ) * height g ^ N := by
        rw [integral_const_mul]; ring
end HasGrowth
end GroundTheory.Automorphic.CuspidalSpectrum
