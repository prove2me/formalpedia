-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_equilibrium_curve_strictly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:17:03.643725+00:00
-- url     : https://prove2.me/submissions/df6b7c67-3f14-402d-b042-a50883fc7129

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ xc : ℝ → N.Flow, Continuous xc ∧ (∀ t, N.WE1 τ g0 t = {xc t}) ∧
      Antitone (fun t => N.G1 g0 (xc t)) ∧
      ∃ T : ℝ, 0 ≤ T ∧ (∀ t, T ≤ t → ∀ y ∈ N.feasible, N.G1 g0 (xc t) ≤ N.G1 g0 y) ∧
        ∀ B : ℝ, (∃ y ∈ N.feasible, N.G1 g0 y ≤ B) → B ≤ N.G1 g0 (xc 0) →
          ∃ t ∈ Set.Icc 0 T, N.G1 g0 (xc t) = B := by
  obtain ⟨xf, hWE, hxf⟩ :=
    (section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm (fun (_ : Unit) => g0)).1
  set xc : ℝ → N.Flow := fun t => xf (fun _ => t) with hxc
  have hW : ∀ t : ℝ, N.WE1 τ g0 t = {xc t} := fun t => hWE (fun _ => t)
  have hmem : ∀ t, xc t ∈ N.WE1 τ g0 t := fun t => by rw [hW]; rfl
  have hcont : Continuous xc := hxf.comp (continuous_pi fun _ => continuous_id)
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hsm x hx y hy hxy).le
  have hmono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → ∀ x₁ ∈ N.WE1 τ g0 s₁, ∀ x₂ ∈ N.WE1 τ g0 s₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂
    exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => s₁) (fun _ => s₂)
      x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hs
  have hanti : Antitone (fun t => N.G1 g0 (xc t)) := by
    intro a b hab
    rcases hab.lt_or_eq with hlt | heq
    · exact hmono a b hlt _ (hmem a) _ (hmem b)
    · rw [heq]
  have hGc : Continuous (fun t => N.G1 g0 (xc t)) := by
    have hc2 : Continuous fun y : N.Flow => N.G1 g0 y := by
      unfold Inst.G1; fun_prop
    exact hc2.comp hcont
  set T : ℝ := ∑ i, |Inst.cor31Term τ g0 i| + 1 with hT
  have hT0 : 0 ≤ T := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset N.I)) =>
      abs_nonneg (Inst.cor31Term τ g0 i))
    linarith
  have hlarge : ∀ t, T ≤ t → ∀ y ∈ N.feasible, N.G1 g0 (xc t) ≤ N.G1 g0 y := by
    intro t ht y hy
    refine (corollary_3_1 N τ hτ g0 hg0).2 t (le_trans hT0 ht) (fun i => ?_) _ (hmem t) y hy
    have h1 : Inst.cor31Term τ g0 i ≤ |Inst.cor31Term τ g0 i| := le_abs_self _
    have h2 : |Inst.cor31Term τ g0 i| ≤ ∑ i, |Inst.cor31Term τ g0 i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (Inst.cor31Term τ g0 i)) (Finset.mem_univ i)
    linarith
  refine ⟨xc, hcont, hW, hanti, T, hT0, hlarge, ?_⟩
  intro B ⟨y, hy, hyB⟩ hB0
  have hBT : N.G1 g0 (xc T) ≤ B := le_trans (hlarge T le_rfl y hy) hyB
  have := intermediate_value_Icc' hT0 hGc.continuousOn ⟨hBT, hB0⟩
  obtain ⟨t, ht, hteq⟩ := this
  exact ⟨t, ht, hteq⟩
