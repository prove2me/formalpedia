-- Prove2me | solution 1 for Noba2021.Bridges.uniformGeneratorFromCutoffErrors
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:06.227294+00:00
-- url     : https://prove2.me/submissions/3aba1de3-a6f1-4204-b0e7-ac6eb27cb465

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (T : ℝ → ℝ → ℝ) (w Γ : ℝ → ℝ)
    (Q : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (energy : ℝ → ℝ) (C : ℝ) (hC : 0≤C)
    (hE : Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 0))
    (hΓ : ∀ η, 0<η → η≤1 → ∀ x, |G η x-Γ x|≤C*energy η)
    (hT : ∀ η, 0<η → η≤1 → ∀ t, 0<t → ∀ x,
      |T t x-Q η t x|≤C*t*energy η)
    (hQ : ∀ η, 0<η → η≤1 → ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ →
      ∀ x, |Q η t x-w x-t*G η x|≤t*ε) :
    ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ → ∀ x, |T t x-w x-t*Γ x|≤t*ε := by
  intro ε hε
  have H := hE.eventually (gt_mem_nhds (show (0:ℝ)<ε/(4*(C+1)) by positivity))
  have hI : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η≤1 := by
    have H₁ : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η<1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    exact H₁.mono (fun _ hz => hz.le)
  have H' : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0<η ∧ η≤1 ∧ energy η<ε/(4*(C+1)) := by
    filter_upwards [self_mem_nhdsWithin,hI,H] with η he hI hE'
    exact ⟨he,hI,hE'⟩
  obtain ⟨η,hη,hη₁,hηE⟩ := H'.exists
  obtain ⟨δ,hδ,h⟩ := hQ η hη hη₁ (ε/2) (by linarith)
  refine ⟨δ,hδ,fun t ht htδ x => ?_⟩
  have hCη : C*energy η≤ε/4 := by
    by_cases h : C=0
    · rw [h,zero_mul]; linarith
    · have H := (lt_div_iff₀ (show 0<4*(C+1) by positivity)).mp hηE
      have H' : 0≤energy η :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hΓ η hη hη₁ x))
          (lt_of_le_of_ne hC (Ne.symm h))
      nlinarith
  have hcut := hT η hη hη₁ t ht x
  have hG := hΓ η hη hη₁ x
  have hD := h t ht htδ x
  rw [show T t x-w x-t*Γ x =
    (T t x-Q η t x)+(Q η t x-w x-t*G η x)+t*(G η x-Γ x) by ring]
  have hS := abs_add_le (T t x-Q η t x) (Q η t x-w x-t*G η x)
  have hS' := abs_add_le ((T t x-Q η t x)+(Q η t x-w x-t*G η x)) (t*(G η x-Γ x))
  rw [abs_mul,abs_of_pos ht] at hS'
  have hB := mul_le_mul_of_nonneg_left hG ht.le
  have hEps := mul_le_mul_of_nonneg_left hCη ht.le
  linarith
