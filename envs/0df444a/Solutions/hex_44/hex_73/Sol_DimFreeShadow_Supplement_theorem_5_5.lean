-- Prove2me | solution 1 for DimFreeShadow.Supplement.theorem_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:59:51.203013+00:00
-- url     : https://prove2.me/submissions/becbc784-6bf7-490d-b858-c2e79b6b4a04

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Theorems.hex_ca.hex_f7.Thm_DimFreeShadow_theorem_1_2

set_option autoImplicit false

open DimFreeShadow

theorem solution :
    ∃ C : ℝ, ∀ (d : Type) [Fintype d] [DecidableEq d] (M : ℕ), 1 ≤ M →
      ∀ E : Fin M → Matrix d d ℂ, (∀ j, QAlgorithms.IsEffect (E j)) →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        ∃ T : ℕ, (T : ℝ) ≤ C * ε⁻¹ ^ 2 * Real.log (2 * M / δ) ^ 3 ∧
          ∃ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
            (g : Z → Fin M → ℝ), IsShadowStrategy E Nz g ε δ := by
  obtain ⟨C, hC⟩ := DimFreeShadow.theorem_1_2
  refine ⟨2 * |C|, ?_⟩
  intro d _ _ M hM E hE ε δ hε hε1 hδ hδ1
  obtain ⟨T, hT, Z, hZ, Nz, g, hs⟩ := hC d M hM E hE ε δ hε hε1 hδ hδ1
  refine ⟨T, ?_, Z, hZ, Nz, g, hs⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set L : ℝ := Real.log (2 * (M : ℝ) / δ) with hL
  have hl1 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl1L : Real.log (2 * (M : ℝ)) ≤ L :=
    Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ]; nlinarith)
  have hl2L : Real.log ((M : ℝ) / δ) ≤ L :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hLhalf : 1 / 2 ≤ L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; nlinarith)
    have := Real.log_two_gt_d9
    linarith
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hε2 : 0 ≤ ε⁻¹ ^ 2 := by positivity
  have hprod : Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) ≤ 2 * L ^ 3 := by
    have h1 : Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) ≤ L * L :=
      mul_le_mul hl1L hl2L hl2 (by linarith)
    have h2 : L * L ≤ 2 * L ^ 3 := by nlinarith
    linarith
  calc (T : ℝ) ≤ C * ε⁻¹ ^ 2 * Real.log (2 * M) * Real.log (M / δ) := hT
    _ ≤ |C| * ε⁻¹ ^ 2 * (Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ)) := by
        have h1 : 0 ≤ ε⁻¹ ^ 2 * Real.log (2 * (M : ℝ)) * Real.log ((M : ℝ) / δ) := by positivity
        have := mul_le_mul_of_nonneg_right (le_abs_self C) h1
        nlinarith [this]
    _ ≤ |C| * ε⁻¹ ^ 2 * (2 * L ^ 3) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hC0 hε2)
    _ = 2 * |C| * ε⁻¹ ^ 2 * Real.log (2 * M / δ) ^ 3 := by rw [hL]; ring
