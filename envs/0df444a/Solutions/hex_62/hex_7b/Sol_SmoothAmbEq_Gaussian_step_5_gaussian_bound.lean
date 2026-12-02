-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.step_5_gaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:58.714868+00:00
-- url     : https://prove2.me/submissions/a544e2bc-53b7-4abd-b584-e6580a64b800

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace S5G

open SmoothAmbEq.Gaussian

lemma zeta_pos' (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.ζ t := by
  unfold Model.ζ
  have := M.hσ; have := M.hσ₀
  positivity

/-- **Appendix G, Step 5**: the condition `2(1-α)σ⁻²(T-t)ζ(t) < 1` on `[0, T]` and the finiteness of
`E[exp(εZ² + (α-1)σ⁻²(t-T)(Z-r)²) | β_t = β]`. -/
theorem step5_gauss (M : Model) (h1 : 1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T)) < M.α) :
    (∀ t ∈ Icc 0 M.T, 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1) ∧
    ∀ t ∈ Icc 0 M.T, ∀ β ε : ℝ,
      2 * ε * M.ζ t + 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1 →
      ∫⁻ z, ENNReal.ofReal (Real.exp (ε * z ^ 2 + (M.α - 1) * (M.σ ^ 2)⁻¹ * (t - M.T) *
        (z - M.r) ^ 2)) ∂(posterior M t β) < ⊤ := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀; have hT := M.hT
  refine ⟨fun t ht => ?_, fun t ht β ε hε => ?_⟩
  · have hz : M.ζ t = M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + t * M.σ₀ ^ 2) := rfl
    have hden : 0 < M.σ ^ 2 + t * M.σ₀ ^ 2 := by nlinarith [ht.1, sq_nonneg M.σ₀, sq_pos_of_pos hσ]
    rw [hz]
    have e : 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * (M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + t * M.σ₀ ^ 2))
        = 2 * (1 - M.α) * (M.T - t) * M.σ₀ ^ 2 / (M.σ ^ 2 + t * M.σ₀ ^ 2) := by
      field_simp
    rw [e, div_lt_one hden]
    rcases le_or_gt (1 - M.α) 0 with h | h
    · have : 2 * (1 - M.α) * (M.T - t) * M.σ₀ ^ 2 ≤ 0 := by
        have := sub_nonneg.2 ht.2
        have : 0 ≤ (M.T - t) * M.σ₀ ^ 2 := by positivity
        nlinarith
      nlinarith [sq_pos_of_pos hσ, sq_nonneg M.σ₀, ht.1]
    · have hb : 2 * (1 - M.α) * M.σ₀ ^ 2 * M.T < M.σ ^ 2 := by
        have h1' : 1 - M.α < 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T)) := by linarith
        have hp : 0 < M.σ₀ ^ 2 * M.T := by positivity
        rw [mul_div_assoc', lt_div_iff₀ hp] at h1'
        nlinarith
      have : 2 * (1 - M.α) * (M.T - t) * M.σ₀ ^ 2 ≤ 2 * (1 - M.α) * M.σ₀ ^ 2 * M.T := by
        have : 0 ≤ 2 * (1 - M.α) * M.σ₀ ^ 2 := by positivity
        nlinarith [ht.1]
      nlinarith [ht.1, sq_nonneg M.σ₀]
  · have hζ := zeta_pos' M ht.1
    set A := ε + (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) with hA
    set B := -2 * M.r * ((1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t)) with hB
    set C0 := (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.r ^ 2 with hC0
    have hAv : 2 * A * ((M.ζ t).toNNReal : ℝ) < 1 := by
      rw [Real.coe_toNNReal _ hζ.le, hA]; linarith
    have hC2 := ((lemma_C_2 β A B (M.ζ t).toNNReal).1 hAv).1
    have e : ∀ z : ℝ, ENNReal.ofReal (Real.exp (ε * z ^ 2 + (M.α - 1) * (M.σ ^ 2)⁻¹ * (t - M.T) *
        (z - M.r) ^ 2)) = ENNReal.ofReal (Real.exp C0) *
          ENNReal.ofReal (Real.exp (A * z ^ 2 + B * z)) := by
      intro z
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [hA, hB, hC0]; ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold SmoothAmbEq.Gaussian.posterior
    rw [hC2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_lt_top

end S5G




open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (hα : 1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T)) < M.α) :
    (∀ t ∈ Icc 0 M.T, 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1) ∧
    ∀ t ∈ Icc 0 M.T, ∀ β ε : ℝ,
      2 * ε * M.ζ t + 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1 →
      ∫⁻ z, ENNReal.ofReal (Real.exp (ε * z ^ 2 + (M.α - 1) * (M.σ ^ 2)⁻¹ * (t - M.T) *
        (z - M.r) ^ 2)) ∂(posterior M t β) < ⊤ :=
  S5G.step5_gauss M hα

