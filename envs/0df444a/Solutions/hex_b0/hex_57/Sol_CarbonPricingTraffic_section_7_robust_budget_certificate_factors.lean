-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_budget_certificate_factors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:05:19.056565+00:00
-- url     : https://prove2.me/submissions/8d339582-03b3-4bab-a3a4-730ad8d42383

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a0.hex_04.Thm_CarbonPricingTraffic_section_7_robust_misspecified_model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : N.Path → ℝ) (ε η δ B l : ℝ) (hl : 0 ≤ l)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hη : ∀ ip, |ghat ip - g ip| ≤ η)
    (hslack : η * ∑ i, N.d i ≤ δ)
    (hmargin : (Fintype.card N.Path : ℝ) * (ε + l * η) ^ 2 * ∑ ip, g ip ^ 2 ≤
      μ ^ 2 * (δ - η * ∑ i, N.d i) ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE1 τhat ghat l) (hxB : N.G1 ghat x ≤ B - δ) :
    ∀ y ∈ N.WE1 τ g l, N.G1 g y ≤ B := by
  intro y hy
  obtain ⟨-, hG⟩ := section_7_robust_misspecified_model N τ τhat μ hμ hsm g ghat l x y hx hy
  have he : ∑ ip, (τhat x ip - τ x ip + l * (ghat ip - g ip)) ^ 2 ≤
      (Fintype.card N.Path : ℝ) * (ε + l * η) ^ 2 := by
    have : ∀ ip ∈ Finset.univ, (τhat x ip - τ x ip + l * (ghat ip - g ip)) ^ 2 ≤
        (ε + l * η) ^ 2 := by
      intro ip _
      have h1 := hε x hx.1 ip
      have h2 : |l * (ghat ip - g ip)| ≤ l * η := by
        rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (hη ip) hl
      have h3 : |τhat x ip - τ x ip + l * (ghat ip - g ip)| ≤ ε + l * η :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
      calc (τhat x ip - τ x ip + l * (ghat ip - g ip)) ^ 2
          = |τhat x ip - τ x ip + l * (ghat ip - g ip)| ^ 2 := (sq_abs _).symm
        _ ≤ (ε + l * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have := Finset.sum_le_sum this
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hg2 : 0 ≤ ∑ ip, g ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have h1 : μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤ μ ^ 2 * (δ - η * ∑ i, N.d i) ^ 2 :=
    hG.trans ((mul_le_mul_of_nonneg_right he hg2).trans hmargin)
  have h2 : (N.G1 g x - N.G1 g y) ^ 2 ≤ (δ - η * ∑ i, N.d i) ^ 2 :=
    le_of_mul_le_mul_left h1 (by positivity)
  have h3 : |N.G1 g x - N.G1 g y| ≤ δ - η * ∑ i, N.d i :=
    abs_le_of_sq_le_sq h2 (by linarith)
  have h4 := (abs_le.mp h3).1
  -- the factor error on the nominal flow
  have hxs : ∑ ip, x ip = ∑ i, N.d i := by
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hx.1.2 i
  have h5 : N.G1 g x - N.G1 ghat x ≤ η * ∑ i, N.d i := by
    unfold Inst.G1
    rw [← Finset.sum_sub_distrib, ← hxs, Finset.mul_sum]
    refine Finset.sum_le_sum fun ip _ => ?_
    have hx0 := hx.1.1 ip
    have hh := hη ip
    rw [abs_sub_comm] at hh
    have : g ip - ghat ip ≤ η := le_trans (le_abs_self _) hh
    nlinarith
  linarith
