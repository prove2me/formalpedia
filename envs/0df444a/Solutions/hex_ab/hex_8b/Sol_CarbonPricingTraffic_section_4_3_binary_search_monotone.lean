-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_binary_search_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:31:55.344409+00:00
-- url     : https://prove2.me/submissions/b2a23842-620d-40fc-880c-336e6227015d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic CarbonPricingTraffic.Inst in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hxlo : ∃ x ∈ N.WE1 τ g0 lo, B < N.G1 g0 x) (hxhi : ∃ x ∈ N.WE1 τ g0 hi, N.G1 g0 x ≤ B)
    (k : ℕ) :
    ∃ a b : ℝ, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ b - a = (hi - lo) / 2 ^ k ∧
      (∃ x ∈ N.WE1 τ g0 a, B < N.G1 g0 x) ∧ (∃ x ∈ N.WE1 τ g0 b, N.G1 g0 x ≤ B) ∧
      (∀ t : ℝ, 0 ≤ t → t < a → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) ∧
      (∀ t : ℝ, b < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) := by
  classical
  have hmono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → ∀ x₁ ∈ N.WE1 τ g0 s₁, ∀ x₂ ∈ N.WE1 τ g0 s₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂
    exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => s₁) (fun _ => s₂)
      x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hs
  have hex : ∀ m : ℝ, ∃ x, x ∈ N.WE1 τ g0 m := by
    intro m
    have hc : ContinuousOn (pricedCost τ (N.single g0) (fun _ => m)) N.feasible := by
      have : pricedCost τ (N.single g0) (fun _ => m) = fun x ip => τ x ip + m * g0 ip := by
        funext x ip; simp [pricedCost, Inst.single]
      rw [this]
      refine continuousOn_pi.2 fun ip => ?_
      exact ((continuous_apply ip).comp_continuousOn hτ).add continuousOn_const
    obtain ⟨x, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hc
    exact ⟨x, hW⟩
  have core : ∀ n : ℕ, ∃ a b : ℝ, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ b - a = (hi - lo) / 2 ^ n ∧
      (∃ x ∈ N.WE1 τ g0 a, B < N.G1 g0 x) ∧ (∃ x ∈ N.WE1 τ g0 b, N.G1 g0 x ≤ B) := by
    intro n
    induction n with
    | zero => exact ⟨lo, hi, le_rfl, hlh, le_rfl, by simp, hxlo, hxhi⟩
    | succ n ih =>
      obtain ⟨a, b, ha, hab, hb, hlen, hA, hB'⟩ := ih
      obtain ⟨xm, hxm⟩ := hex ((a + b) / 2)
      have h2 : (hi - lo) / 2 ^ (n + 1) = (b - a) / 2 := by rw [hlen, pow_succ]; ring
      rcases le_or_gt (N.G1 g0 xm) B with h | h
      · exact ⟨a, (a + b) / 2, ha, by linarith, by linarith, by rw [h2]; ring, hA, ⟨xm, hxm, h⟩⟩
      · exact ⟨(a + b) / 2, b, by linarith, by linarith, hb, by rw [h2]; ring, ⟨xm, hxm, h⟩, hB'⟩
  obtain ⟨a, b, ha, hab, hb, hlen, ⟨xa, hxa, hGa⟩, ⟨xb, hxb, hGb⟩⟩ := core k
  refine ⟨a, b, ha, hab, hb, hlen, ⟨xa, hxa, hGa⟩, ⟨xb, hxb, hGb⟩, ?_, ?_⟩
  · intro t ht hta x hx
    have := hmono t a hta x hx xa hxa
    linarith
  · intro t hbt x hx
    have := hmono b t hbt xb hxb x hx
    linarith
