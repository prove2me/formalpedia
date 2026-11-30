-- Prove2me | solution 1 for exists_uniform_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:37.753605+00:00
-- url     : https://prove2.me/submissions/66d5659c-2831-42c6-9d2c-6984584341d7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {K : Set ℝ} (hK : IsCompact K) {T : ℝ → E →L[ℂ] E}
    (hT : ContinuousOn T K) (hloc : ∀ p ∈ K, ∃ g > 0, ∀ x, g * ‖x‖ ≤ ‖T p x‖) :
    ∃ c > 0, ∀ p ∈ K, ∀ x, c * ‖x‖ ≤ ‖T p x‖ := by
  by_contra H
  push_neg at H
  choose p hpK x hx using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨p₀, hp₀K, φ, hφ, hlim⟩ := hK.tendsto_subseq hpK
  obtain ⟨g, hg, hgx⟩ := hloc p₀ hp₀K
  have hTlim : Tendsto (fun n => T (p (φ n))) atTop (𝓝 (T p₀)) :=
    (hT p₀ hp₀K).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hpK _⟩)
  have h1 : ∀ᶠ n in atTop, ‖T (p (φ n)) - T p₀‖ < g / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hTlim).eventually (gt_mem_nhds (half_pos hg))
  have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < g / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hg))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hy := hx (φ n)
  have hy0 : x (φ n) ≠ 0 := by
    intro h; rw [h] at hy; simp at hy
  have hny : 0 < ‖x (φ n)‖ := norm_pos_iff.2 hy0
  have h3 := hgx (x (φ n))
  have h4 : ‖T p₀ (x (φ n))‖ ≤ ‖T (p (φ n)) (x (φ n))‖ +
      ‖T (p (φ n)) - T p₀‖ * ‖x (φ n)‖ := by
    have e : T p₀ (x (φ n)) = T (p (φ n)) (x (φ n)) - (T (p (φ n)) - T p₀) (x (φ n)) := by
      simp
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_right ((T (p (φ n)) - T p₀).le_opNorm _) _)
  have h5 : ‖T (p (φ n)) - T p₀‖ * ‖x (φ n)‖ ≤ g / 2 * ‖x (φ n)‖ :=
    mul_le_mul_of_nonneg_right hn1.le (norm_nonneg _)
  have h6 : 1 / ((φ n : ℝ) + 1) * ‖x (φ n)‖ ≤ g / 2 * ‖x (φ n)‖ :=
    mul_le_mul_of_nonneg_right hn2.le (norm_nonneg _)
  nlinarith
