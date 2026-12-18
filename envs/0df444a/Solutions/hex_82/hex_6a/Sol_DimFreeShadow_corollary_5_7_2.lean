-- Prove2me | solution 2 for DimFreeShadow.corollary_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:58:42.756929+00:00
-- url     : https://prove2.me/submissions/ae30a7b6-250f-4f1f-b252-9c4484914cf3

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Theorems.hex_ca.hex_f7.Thm_DimFreeShadow_theorem_1_2

set_option autoImplicit false

open DimFreeShadow

theorem solution :
    ∃ C : ℝ, ∀ (d : Type) [Fintype d] [DecidableEq d] (M : ℕ), 1 ≤ M →
      ∀ E : Fin M → Matrix d d ℂ, (∀ j, QAlgorithms.IsEffect (E j)) →
      ∀ ϵ δ : ℝ, 0 < ϵ → ϵ < 1 → 0 < δ → δ < 1 →
        ∃ T : ℕ, (T : ℝ) ≤ C * ϵ⁻¹ ^ 4 * Real.log (2 * M) * Real.log (2 * M / δ) ∧
          ∃ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
            (g : Z → Fin M → ℝ), IsShadowStrategy E Nz g ϵ δ := by
  obtain ⟨C, hC⟩ := DimFreeShadow.theorem_1_2
  refine ⟨|C|, ?_⟩
  intro d _ _ M hM E hE ϵ δ hϵ hϵ1 hδ hδ1
  obtain ⟨T, hT, Z, hZ, Nz, g, hs⟩ := hC d M hM E hE ϵ δ hϵ hϵ1.le hδ hδ1
  refine ⟨T, ?_, Z, hZ, Nz, g, hs⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hl1 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl3 : Real.log ((M : ℝ) / δ) ≤ Real.log (2 * (M : ℝ) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hinv : 1 ≤ ϵ⁻¹ := (one_le_inv₀ hϵ).mpr hϵ1.le
  have hp2 : ϵ⁻¹ ^ 2 ≤ ϵ⁻¹ ^ 4 := pow_le_pow_right₀ hinv (by norm_num)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  calc (T : ℝ) ≤ C * ϵ⁻¹ ^ 2 * Real.log (2 * M) * Real.log (M / δ) := hT
    _ ≤ |C| * ϵ⁻¹ ^ 2 * Real.log (2 * M) * Real.log (M / δ) := by
        have h1 : 0 ≤ ϵ⁻¹ ^ 2 * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) := by positivity
        have := mul_le_mul_of_nonneg_right (le_abs_self C) h1
        linarith [this]
    _ ≤ |C| * ϵ⁻¹ ^ 4 * Real.log (2 * M) * Real.log (2 * M / δ) := by
        have h1 : |C| * ϵ⁻¹ ^ 2 ≤ |C| * ϵ⁻¹ ^ 4 := mul_le_mul_of_nonneg_left hp2 hC0
        have h2 : |C| * ϵ⁻¹ ^ 2 * Real.log (2 * (M : ℝ)) ≤ |C| * ϵ⁻¹ ^ 4 * Real.log (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hl1
        calc |C| * ϵ⁻¹ ^ 2 * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ)
            ≤ |C| * ϵ⁻¹ ^ 4 * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) :=
              mul_le_mul_of_nonneg_right h2 hl2
          _ ≤ |C| * ϵ⁻¹ ^ 4 * Real.log (2 * (M : ℝ)) * Real.log (2 * (M : ℝ) / δ) :=
              mul_le_mul_of_nonneg_left hl3 (by positivity)
