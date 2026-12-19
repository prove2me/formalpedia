-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_recycling_gains
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:20:57.18881+00:00
-- url     : https://prove2.me/submissions/cccaedbb-9c38-460e-bf42-f89cdfbc4f5d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_af.hex_9a.Thm_CarbonPricingTraffic_section_7_revenue_recycling

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ)
    (x₀ x : N.Flow) (h₀ : x₀ ∈ N.WE1 τ g0 0) (hx : x ∈ N.WE1 τ g0 lam) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩ + l * g0 ⟨i, p⟩)
    let n : N.I → ℝ := fun i => π lam x i - lam * (N.G1 g0 x / ∑ j, N.d j)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    ∑ i, N.d i * (n i - π 0 x₀ i) = T x - T x₀ ∧
    (T x < T x₀ → ∃ i, n i < π 0 x₀ i) ∧ (T x₀ < T x → ∃ i, π 0 x₀ i < n i) ∧
    (∀ i₀ : N.I, (∀ i, i = i₀) → n i₀ - π 0 x₀ i₀ = (T x - T x₀) / N.d i₀) := by
  intro π n T
  obtain ⟨-, -, A⟩ := section_7_revenue_recycling N τ g0 lam x hx
  obtain ⟨-, -, B⟩ := section_7_revenue_recycling N τ g0 0 x₀ h₀
  have hB : ∑ i, N.d i * π 0 x₀ i = T x₀ := by
    simpa [π, T] using B
  have hsum : ∑ i, N.d i * (n i - π 0 x₀ i) = T x - T x₀ := by
    have e : ∑ i, N.d i * (n i - π 0 x₀ i) =
        ∑ i, N.d i * n i - ∑ i, N.d i * π 0 x₀ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, hB]
    exact congrArg (· - T x₀) A
  refine ⟨hsum, fun h => ?_, fun h => ?_, fun i₀ hI => ?_⟩
  · by_contra hc
    push Not at hc
    have : 0 ≤ ∑ i, N.d i * (n i - π 0 x₀ i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (N.d_pos i).le (by linarith [hc i])
    linarith
  · by_contra hc
    push Not at hc
    have : ∑ i, N.d i * (n i - π 0 x₀ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (N.d_pos i).le
        (by linarith [hc i])
    linarith
  · have hu : ∀ f : N.I → ℝ, ∑ i, f i = f i₀ := by
      intro f
      rw [Finset.sum_eq_single i₀]
      · intro b _ hb; exact absurd (hI b) hb
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hu] at hsum
    have hd := (N.d_pos i₀).ne'
    field_simp
    linarith
