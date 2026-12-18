-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_2_factor_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:17:58.939642+00:00
-- url     : https://prove2.me/submissions/477f478b-5509-44a7-9fc2-f159c0a89252

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_41.hex_0d.Thm_CarbonPricingTraffic_corollary_4_2_factor
import Theorems.hex_ea.hex_7a.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_sandwich
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1

open CarbonPricingTraffic in
theorem solution :
    let C : FunctionClass := fun N c => ContinuousOn c N.feasible ∧
        (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
        ∃ (Ψ : N.Flow → ℝ) (κ : ℝ), 0 ≤ κ ∧ IsConvexPotential N.feasible Ψ c ∧
          PosHomogeneous Ψ κ
    priceOfStability C = 1 ∧ implementabilityFactor C = 1 ∧ smoothnessBound C = 1 := by
  intro C
  obtain ⟨hσ, hR⟩ := corollary_4_2_factor
  have hC : IsContinuousClass C := fun N c hc => ⟨hc.1, hc.2.1⟩
  have hP := proposition_3_1 C hC
  have hPoS : 1 ≤ priceOfStability C := by
    let N : Inst := { I := Unit, P := fun _ => Unit, d := fun _ => 1, d_pos := fun _ => one_pos }
    let δ : Unit → N.Path → ℝ := fun _ _ => 1
    let a : ℝ → Unit → ℝ := fun _ _ => 1
    let K : Finset ℝ := {0}
    let c : N.Flow → N.Flow := fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    let Ψ : N.Flow → ℝ := fun x => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1)
    have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), ()⟩ := by
      intro f
      rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_unique]
    have hc1 : ∀ x : N.Flow, ∀ k, c x k = 1 := by
      intro x k; simp [c, K, δ, a]
    have hΨ : ∀ x : N.Flow, Ψ x = x ⟨(), ()⟩ := by
      intro x; simp [Ψ, K, δ, a, hsum]
    obtain ⟨hpot, -⟩ := corollary_4_3_polynomial_sandwich δ (fun _ _ => zero_le_one) K 0
      (fun κ hκ => by simp [K] at hκ; simp [hκ]) a (fun _ _ => zero_le_one)
    have hmem : C N c := by
      refine ⟨Continuous.continuousOn ?_, fun x _ ip => by rw [hc1 x ip]; exact zero_le_one, Ψ, 1, zero_le_one,
        ⟨⟨hpot.1.1, fun x _ => hpot.1.2 x (fun ip => ?_)⟩, hpot.2⟩, fun s hs x _ => ?_⟩
      · have : c = fun _ _ => 1 := by funext x k; exact hc1 x k
        rw [this]; exact continuous_const
      · exact ‹x ∈ N.feasible›.1 ip
      · rw [hΨ, hΨ, Real.rpow_one, smul_eq_mul]; rfl
    have hfe : ∀ x ∈ N.feasible, x ⟨(), ()⟩ = 1 := by
      intro x hx; have := hx.2 (); rw [Fintype.sum_unique] at this; exact this
    have htt : ∀ x : N.Flow, totalTravel c x = x ⟨(), ()⟩ := by
      intro x; unfold totalTravel; rw [hsum, hc1 x ⟨(), ()⟩, one_mul]
    let x1 : N.Flow := fun _ => 1
    have hx1 : x1 ∈ N.feasible := by
      refine ⟨fun _ => zero_le_one, fun i => ?_⟩
      rw [Fintype.sum_unique]
    have hnum : ENNReal.ofReal 1 ≤ ⨅ (x : N.Flow) (_ : N.IsWardrop c x),
        ENNReal.ofReal (totalTravel c x) :=
      le_iInf₂ fun x hx => by rw [htt, hfe x hx.1]
    have hden : (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel c x)) ≤
        ENNReal.ofReal 1 := (iInf₂_le x1 hx1).trans (by rw [htt])
    unfold priceOfStability
    refine le_iSup_of_le N (le_iSup_of_le c (le_iSup_of_le hmem ?_))
    calc (1 : ENNReal) = ENNReal.ofReal 1 / ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
      _ ≤ _ := ENNReal.div_le_div hnum hden
  refine ⟨le_antisymm (hP.trans (hσ.trans hR)) hPoS,
    le_antisymm (hσ.trans hR) (hPoS.trans hP), le_antisymm hR (hPoS.trans (hP.trans hσ))⟩
