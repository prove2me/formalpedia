-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_budget_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:54.705049+00:00
-- url     : https://prove2.me/submissions/c77df15a-ae64-4170-848a-3a227dc17cbd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a0.hex_04.Thm_CarbonPricingTraffic_section_7_robust_misspecified_model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (ε δ B l : ℝ) (hδ : 0 ≤ δ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hmargin : (Fintype.card N.Path : ℝ) * ε ^ 2 * ∑ ip, g ip ^ 2 ≤ μ ^ 2 * δ ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE1 τhat g l) (hxB : N.G1 g x ≤ B - δ) :
    ∀ y ∈ N.WE1 τ g l, N.G1 g y ≤ B := by
  intro y hy
  obtain ⟨-, hG⟩ := section_7_robust_misspecified_model N τ τhat μ hμ hsm g g l x y hx hy
  have he : ∑ ip, (τhat x ip - τ x ip + l * (g ip - g ip)) ^ 2 ≤
      (Fintype.card N.Path : ℝ) * ε ^ 2 := by
    have : ∀ ip ∈ Finset.univ, (τhat x ip - τ x ip + l * (g ip - g ip)) ^ 2 ≤ ε ^ 2 := by
      intro ip _
      rw [sub_self, mul_zero, add_zero]
      have h := hε x hx.1 ip
      have h0 : 0 ≤ ε := le_trans (abs_nonneg _) h
      calc (τhat x ip - τ x ip) ^ 2 = |τhat x ip - τ x ip| ^ 2 := (sq_abs _).symm
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    have := Finset.sum_le_sum this
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hg2 : 0 ≤ ∑ ip, g ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have h1 : μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤ μ ^ 2 * δ ^ 2 :=
    hG.trans ((mul_le_mul_of_nonneg_right he hg2).trans hmargin)
  have h2 : (N.G1 g x - N.G1 g y) ^ 2 ≤ δ ^ 2 :=
    le_of_mul_le_mul_left h1 (by positivity)
  have h3 : |N.G1 g x - N.G1 g y| ≤ δ := abs_le_of_sq_le_sq h2 hδ
  have h4 := (abs_le.mp h3).1
  linarith
