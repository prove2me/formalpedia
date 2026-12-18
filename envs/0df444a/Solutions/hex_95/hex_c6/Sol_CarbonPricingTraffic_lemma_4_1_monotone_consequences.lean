-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_monotone_consequences
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:29:10.670301+00:00
-- url     : https://prove2.me/submissions/76684cce-96c6-443b-91d6-aa6bf09b6f94

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    (∀ B : ℝ, 0 ≤ B → ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ N.WE1 τ g0 t₀, N.G1 g0 x₀ ≤ B → ∀ t : ℝ, t₀ < t →
      (N.WE1 τ g0 t).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) ∧
        N.StrictlyImplementable τ (N.single g0) (fun _ => B)) ∧
    Set.Countable {t : ℝ | ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t, N.G1 g0 x ≠ N.G1 g0 y} := by
  have hmono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → ∀ x₁ ∈ N.WE1 τ g0 s₁, ∀ x₂ ∈ N.WE1 τ g0 s₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂
    exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => s₁) (fun _ => s₂)
      x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hs
  have hcont : ∀ t : ℝ, ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => t)) N.feasible := by
    intro t
    refine continuousOn_pi.2 fun ip => ?_
    have hc : ContinuousOn (fun y : N.Flow => ∑ j : Unit, (fun _ => t) j * N.single g0 j y ip)
        N.feasible := by
      simp only [Inst.single]
      exact continuousOn_const
    exact ((continuous_apply ip).comp_continuousOn hτ).add hc
  refine ⟨fun B hB t₀ ht₀ x₀ hx₀ hx₀B t ht => ?_, ?_⟩
  · obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N _ (hcont t)
    have hx : x ∈ N.WE1 τ g0 t := hw
    have hall : ∀ y ∈ N.WE1 τ g0 t, N.G1 g0 y ≤ B := fun y hy =>
      le_trans (hmono t₀ t ht x₀ hx₀ y hy) hx₀B
    refine ⟨⟨x, hx⟩, hall, fun _ => hB, fun _ => t, fun _ => by linarith,
      ⟨x, hx, fun _ => hall x hx⟩, fun y hy _ => hall y hy⟩
  · set A := {t : ℝ | ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t, N.G1 g0 x ≠ N.G1 g0 y}
    have hA : ∀ t ∈ A, ∃ q : ℚ, ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t,
        N.G1 g0 y < q ∧ (q : ℝ) < N.G1 g0 x := by
      rintro t ⟨x, hx, y, hy, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
        exact ⟨q, y, hy, x, hx, h1, h2⟩
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
        exact ⟨q, x, hx, y, hy, h1, h2⟩
    choose! f hf using hA
    have hinj : Set.InjOn f A := by
      intro t₁ h₁ t₂ h₂ he
      obtain ⟨x₁, hx₁, y₁, hy₁, a₁, b₁⟩ := hf t₁ h₁
      obtain ⟨x₂, hx₂, y₂, hy₂, a₂, b₂⟩ := hf t₂ h₂
      rw [he] at a₁ b₁
      rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · have := hmono t₁ t₂ hlt y₁ hy₁ x₂ hx₂
        linarith
      · exact heq
      · have := hmono t₂ t₁ hgt y₂ hy₂ x₁ hx₁
        linarith
    exact (Set.mapsTo_univ f A).countable_of_injOn hinj Set.countable_univ
