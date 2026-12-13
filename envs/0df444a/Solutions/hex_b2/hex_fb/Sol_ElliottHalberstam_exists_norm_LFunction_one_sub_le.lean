-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LFunction_one_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:56.766583+00:00
-- url     : https://prove2.me/submissions/c1909485-1408-4c85-9429-31b90ef8f327

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_d0.hex_b0.Thm_ElliottHalberstam_exists_norm_LSeries_periodic_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

/-- The bound for a non-principal Dirichlet character. -/
theorem exists_norm_LSeries_char_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le j
  exact ⟨C, hC, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end Main

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
        ≤ C * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_LSeries_char_le 1
  refine ⟨max (16 * C₁) 1, le_max_right _ _, fun q _ χ hχ s hs hs2 him ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  set f : ℕ → ℂ := fun n : ℕ ↦ χ n with hf
  set Cd : ℝ := 16 * C₁ * (1 + Real.log q) ^ 2 with hCd
  set U : Set ℂ := {z | 1 < z.re} ∩ Metric.closedBall 0 3 with hU
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt 1).inter (convex_closedBall 0 3)
  have hderiv : ∀ z ∈ U, HasDerivWithinAt (LSeries f) (-LSeries (LSeries.logMul f) z) U z := by
    intro z hz
    refine (LSeries_hasDerivAt ?_).hasDerivWithinAt
    rw [hf, DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q) χ]
    exact_mod_cast hz.1
  have hbound : ∀ z ∈ U, ‖-LSeries (LSeries.logMul f) z‖ ≤ Cd := by
    intro z hz
    rw [norm_neg]
    have hcongr : LSeries (LSeries.logMul f) z
        = LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ 1) z :=
      LSeries_congr (fun {n} _ ↦ by simp [LSeries.logMul, hf, Complex.natCast_log, mul_comm]) z
    rw [hcongr]
    have hz3 : ‖z‖ ≤ 3 := by simpa using hz.2
    have h := h₁ q χ hχ z hz.1.le
    have hlog : Real.log (q * ((1 : ℕ) + ‖z‖)) ≤ 3 + Real.log q := by
      have h1 : Real.log (q * ((1 : ℕ) + ‖z‖)) ≤ Real.log (4 * q) := by
        refine Real.log_le_log (by have := norm_nonneg z; push_cast; nlinarith) ?_
        push_cast; nlinarith
      rw [Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num)
        (show (q : ℝ) ≠ 0 by linarith)] at h1
      have h4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      linarith
    have hlog0 : 0 ≤ Real.log (q * ((1 : ℕ) + ‖z‖)) :=
      Real.log_nonneg (by have := norm_nonneg z; push_cast; nlinarith)
    have hsq : (1 + Real.log (q * ((1 : ℕ) + ‖z‖))) ^ (1 + 1) ≤ (4 * (1 + Real.log q)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ ≤ C₁ * (1 + Real.log (q * ((1 : ℕ) + ‖z‖))) ^ (1 + 1) := h
      _ ≤ C₁ * (4 * (1 + Real.log q)) ^ 2 := mul_le_mul_of_nonneg_left hsq hC₁.le
      _ = Cd := by rw [hCd]; ring
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im s
    have : |s.re| ≤ 2 := by rw [abs_of_pos (by linarith)]; exact hs2
    linarith
  have hlip : ∀ σ' : ℝ, 1 < σ' → σ' ≤ 2 →
      ‖LSeries f s - LSeries f σ'‖ ≤ Cd * ‖s - σ'‖ := by
    intro σ' h1 h2
    refine hUc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound ⟨?_, ?_⟩ hsU
    · simpa using h1
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]; linarith
  have hcont : Tendsto (fun σ' : ℝ ↦ ‖LSeries f s - DirichletCharacter.LFunction χ (σ' : ℂ)‖)
      (𝓝[>] 1) (𝓝 ‖LSeries f s - DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)‖) :=
    ((continuous_const.sub ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)).norm.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hcont2 : Tendsto (fun σ' : ℝ ↦ Cd * ‖s - (σ' : ℂ)‖) (𝓝[>] 1)
      (𝓝 (Cd * ‖s - ((1 : ℝ) : ℂ)‖)) :=
    ((continuous_const.mul (continuous_const.sub Complex.continuous_ofReal).norm).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ σ' : ℝ in 𝓝[>] (1 : ℝ),
      ‖LSeries f s - DirichletCharacter.LFunction χ (σ' : ℂ)‖ ≤ Cd * ‖s - (σ' : ℂ)‖ := by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ' hσ'
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ'.1)]
    exact hlip σ' hσ'.1 hσ'.2
  have hfin := le_of_tendsto_of_tendsto hcont hcont2 hev
  rw [Complex.ofReal_one] at hfin
  refine hfin.trans ?_
  rw [hCd]
  have h0 : 0 ≤ ‖s - 1‖ * (1 + Real.log q) ^ 2 := by positivity
  calc 16 * C₁ * (1 + Real.log q) ^ 2 * ‖s - 1‖
      = 16 * C₁ * (‖s - 1‖ * (1 + Real.log q) ^ 2) := by ring
    _ ≤ max (16 * C₁) 1 * (‖s - 1‖ * (1 + Real.log q) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ = max (16 * C₁) 1 * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by ring
