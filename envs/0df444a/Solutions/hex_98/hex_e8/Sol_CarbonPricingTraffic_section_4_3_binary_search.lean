-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_binary_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:44:31.271261+00:00
-- url     : https://prove2.me/submissions/4776ad8a-f40b-4869-83db-a5865e5eb4e0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic CarbonPricingTraffic.Inst in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hxlo : ∃ x ∈ N.WE1 τ g0 lo, B < N.G1 g0 x) (hxhi : ∃ x ∈ N.WE1 τ g0 hi, N.G1 g0 x ≤ B)
    (k : ℕ) :
    ∃ a b : ℝ, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ b - a = (hi - lo) / 2 ^ k ∧
      (∃ x ∈ N.WE1 τ g0 a, B < N.G1 g0 x) ∧ (∃ x ∈ N.WE1 τ g0 b, N.G1 g0 x ≤ B) ∧
      (∀ t : ℝ, 0 ≤ t → t < a → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) ∧
      (∀ t : ℝ, b < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) := by
  classical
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
    have := (lemma_4_1 N τ Φ hΦ g0 hg0 t a ht hta x xa hx hxa).1
    linarith
  · intro t hbt x hx
    have := (lemma_4_1 N τ Φ hΦ g0 hg0 b t (by linarith) hbt xb x hxb hx).1
    linarith
