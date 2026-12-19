-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_emission_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:22.361482+00:00
-- url     : https://prove2.me/submissions/433a7f15-f807-4cdb-a9c7-492924ed1ab5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg : ∀ ip, 0 ≤ g0 ip) :
    (∀ κ lam : ℝ, N.WE1 τ (fun ip => κ * g0 ip) lam = N.WE1 τ g0 (κ * lam)) ∧
    (∀ κ₁ κ₂ lam B : ℝ, 0 < κ₁ → 0 ≤ lam → (N.WE1 τ g0 (κ₁ * lam)).Nonempty →
      (∀ y ∈ N.WE1 τ g0 (κ₁ * lam), κ₂ * N.G1 g0 y ≤ B) →
      ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ x ∈ N.WE1 τ (fun ip => κ * g0 ip) lam,
        N.G1 (fun ip => κ * g0 ip) x ≤ B) := by
  have hscale : ∀ κ lam : ℝ, N.WE1 τ (fun ip => κ * g0 ip) lam = N.WE1 τ g0 (κ * lam) := by
    intro κ lam
    have hcost : Inst.pricedCost τ (N.single (fun ip => κ * g0 ip)) (fun _ => lam) =
        Inst.pricedCost τ (N.single g0) (fun _ => κ * lam) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
      ring
    show N.WE τ (N.single (fun ip => κ * g0 ip)) (fun _ => lam) =
      N.WE τ (N.single g0) (fun _ => κ * lam)
    unfold Inst.WE
    rw [hcost]
  refine ⟨hscale, fun κ₁ κ₂ lam B hκ₁ hlam hne hcert κ hκ x hx => ?_⟩
  rw [hscale] at hx
  obtain ⟨y, hy⟩ := hne
  have hκpos : 0 < κ := lt_of_lt_of_le hκ₁ hκ.1
  -- the nominal emission at the true equilibrium is at most that at the certificate flow
  have hG : N.G1 g0 x ≤ N.G1 g0 y ∨ κ * lam = κ₁ * lam := by
    rcases (mul_le_mul_of_nonneg_right hκ.1 hlam).lt_or_eq with hlt | heq
    · left
      have := (lemma_4_1_monotone_costs N τ hmon (fun _ => g0) (fun _ => κ₁ * lam)
        (fun _ => κ * lam) y x hy hx).2.2 () (fun k hk => absurd rfl hk) hlt
      exact this
    · right; exact heq.symm
  have hx0 : 0 ≤ N.G1 g0 x := by
    refine Finset.sum_nonneg fun ip _ => mul_nonneg (hg ip) ?_
    exact hx.1.1 ip
  have hbound : κ₂ * N.G1 g0 x ≤ B := by
    rcases hG with h | h
    · have h2 := hcert y hy
      have hκ₂ : 0 ≤ κ₂ := le_trans hκpos.le hκ.2
      nlinarith [mul_le_mul_of_nonneg_left h hκ₂]
    · rw [h] at hx; exact hcert x hx
  have hrw : N.G1 (fun ip => κ * g0 ip) x = κ * N.G1 g0 x := by
    simp only [Inst.G1, Finset.mul_sum, mul_assoc]
  rw [hrw]
  nlinarith [mul_le_mul_of_nonneg_right hκ.2 hx0]
