-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_emission_channel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:08:22.243532+00:00
-- url     : https://prove2.me/submissions/34fa3c00-1e77-42cb-a300-7434239b0a33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_3e.hex_73.Thm_CarbonPricingTraffic_section_7_speed_dependent_distance_floor

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (ℓ : N.Path → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ x : N.Flow, N.totalExt g () x = a * N.G1 ℓ x + c * ∑ ip, τ x ip * x ip) ∧
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) →
      N.totalExt g () x₂ - N.totalExt g () x₁ ≤
        c * (∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip)) ∧
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) → N.totalExt g () x₁ < N.totalExt g () x₂ →
      0 < c ∧ ∑ ip, τ x₁ ip * x₁ ip < ∑ ip, τ x₂ ip * x₂ ip) := by
  intro g
  have hsplit : ∀ x : N.Flow, N.totalExt g () x = a * N.G1 ℓ x + c * ∑ ip, τ x ip * x ip := by
    intro x
    simp only [Inst.totalExt, Inst.G1, g, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  have hL := (section_7_speed_dependent_distance_floor N τ hmon ℓ a c ha hc).1
  have part2 : ∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ →
      x₁ ∈ N.WE τ g (fun _ => l₁) → x₂ ∈ N.WE τ g (fun _ => l₂) →
      N.totalExt g () x₂ - N.totalExt g () x₁ ≤
        c * (∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip) := by
    intro l₁ l₂ x₁ x₂ h0 h12 h1 h2
    have hd : N.G1 ℓ x₂ ≤ N.G1 ℓ x₁ := hL l₁ l₂ x₁ x₂ h0 h12 h1 h2
    rw [hsplit, hsplit]
    nlinarith
  refine ⟨hsplit, part2, fun l₁ l₂ x₁ x₂ h0 h12 h1 h2 hlt => ?_⟩
  have hb := part2 l₁ l₂ x₁ x₂ h0 h12 h1 h2
  have hpos : 0 < c * (∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip) := by linarith
  rcases hc.lt_or_eq with hc' | hc'
  · refine ⟨hc', ?_⟩
    have := (mul_pos_iff_of_pos_left hc').1 hpos
    linarith
  · rw [← hc', zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
