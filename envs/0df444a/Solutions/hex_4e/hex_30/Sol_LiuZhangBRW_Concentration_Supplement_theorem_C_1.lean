-- Prove2me | solution 1 for LiuZhangBRW.Concentration.Supplement.theorem_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:41.674831+00:00
-- url     : https://prove2.me/submissions/8fa34a89-8b72-4070-8477-e15e6b8cab3b

import Mathlib
import Theorems.hex_67.hex_bd.Thm_LefebvreVariations_liuzhang_brw_offspring_to_progeny

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hsub : ∑' k : ℕ, (k : ENNReal) * p k < 1)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    (∃ θ : ℝ, 0 < θ ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (ξ 0 0 ω : ℝ))) ∂P < ⊤) ↔
      (∃ δ : ℝ, 0 < δ ∧
        ∫⁻ ω, (⨆ N : ℕ, ENNReal.ofReal
          (Real.exp (δ * ∑ j ∈ Finset.range N, (Z j ω : ℝ)))) ∂P < ⊤) := by
  constructor
  · exact LefebvreVariations.liuzhang_brw_offspring_to_progeny P p hsub ξ hξ_meas hξ_indep
      hξ_law Z hZ0 hZ
  · rintro ⟨δ, hδ, hfin⟩
    refine ⟨δ, hδ, lt_of_le_of_lt (lintegral_mono fun ω => ?_) hfin⟩
    have hZ1 : Z 1 ω = ξ 0 0 ω := by
      have h := hZ 0 ω
      rw [hZ0 ω] at h
      simpa using h
    have h1 : (ξ 0 0 ω : ℝ) ≤ ∑ j ∈ Finset.range 2, (Z j ω : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hZ1, hZ0 ω]
      have : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_nonneg 1
      linarith
    refine le_trans ?_ (le_iSup (fun N : ℕ => ENNReal.ofReal
          (Real.exp (δ * ∑ j ∈ Finset.range N, (Z j ω : ℝ)))) 2)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left h1 hδ.le
