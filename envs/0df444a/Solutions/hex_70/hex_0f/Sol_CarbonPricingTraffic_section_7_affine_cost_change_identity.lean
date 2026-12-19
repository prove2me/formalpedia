-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_cost_change_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:21:30.173693+00:00
-- url     : https://prove2.me/submissions/d6e02f0a-e672-4d66-b751-85a59f37f922

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let π : ℝ → N.Flow → N.I → ℝ := fun l x i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => c l x ⟨i, q⟩)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        ∑ p, x₁ p * ∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * N.G1 g0 x₁) ∧
    (∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        ∑ p, x₂ p * ∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * N.G1 g0 x₂) ∧
    ((∀ p q, A p q = A q p) →
      ∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        (l₂ - l₁) * (N.G1 g0 x₁ + N.G1 g0 x₂) / 2 +
          (∑ p, x₂ p * ∑ q, A p q * x₂ q - ∑ p, x₁ p * ∑ q, A p q * x₁ q) / 2) := by
  intro τ c π hx₁ hx₂ hS
  have hx₁' := hx₁
  have hx₂' := hx₂
  obtain ⟨⟨h0₁, hd₁⟩, hw₁⟩ := hx₁'
  obtain ⟨⟨h0₂, hd₂⟩, hw₂⟩ := hx₂'
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + l * g0 ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  -- a tight path has cost equal to the minimum
  have tight_eq : ∀ (l : ℝ) (x : N.Flow) (i : N.I) (p : N.P i),
      (∀ r : N.P i, c l x ⟨i, p⟩ ≤ c l x ⟨i, r⟩) → c l x ⟨i, p⟩ = π l x i := by
    intro l x i p hp
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun r _ => hp r
    · exact Finset.inf'_le _ (Finset.mem_univ p)
  -- on a tight path the cost change is (AΔ)_p + κ g_p
  have K : ∀ (i : N.I) (p : N.P i), (∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      π l₂ x₂ i - π l₁ x₁ i = ∑ q, A ⟨i, p⟩ q * (x₂ q - x₁ q) + (l₂ - l₁) * g0 ⟨i, p⟩ := by
    intro i p hp
    have hp2 := (hS ⟨i, p⟩).1 hp
    rw [← tight_eq l₁ x₁ i p hp, ← tight_eq l₂ x₂ i p hp2, hc, hc]
    have : ∑ q, A ⟨i, p⟩ q * (x₂ q - x₁ q) =
        ∑ q, A ⟨i, p⟩ q * x₂ q - ∑ q, A ⟨i, p⟩ q * x₁ q := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [this]; ring
  -- weighted sums
  have hsum : ∀ x : N.Flow, x ∈ N.feasible →
      (∀ (i : N.I) (p : N.P i), 0 < x ⟨i, p⟩ → ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      ∑ p, x p * (∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * g0 p) =
        ∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) := by
    intro x hx htight
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ p : N.P i, x ⟨i, p⟩ * (∑ q, A ⟨i, p⟩ q * (x₂ q - x₁ q) + (l₂ - l₁) * g0 ⟨i, p⟩) =
        x ⟨i, p⟩ * (π l₂ x₂ i - π l₁ x₁ i) := by
      intro p
      rcases (hx.1 ⟨i, p⟩).lt_or_eq with hpos | hz
      · rw [K i p (htight i p hpos)]
      · rw [← hz, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul, hx.2 i]
  have t1 : ∀ (i : N.I) (p : N.P i), 0 < x₁ ⟨i, p⟩ →
      ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩ := fun i p hp r => hw₁ i p r hp
  have t2 : ∀ (i : N.I) (p : N.P i), 0 < x₂ ⟨i, p⟩ →
      ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩ :=
    fun i p hp => (hS ⟨i, p⟩).2 (fun r => hw₂ i p r hp)
  have split : ∀ x : N.Flow, ∑ p, x p * (∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * g0 p) =
      ∑ p, x p * ∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * N.G1 g0 x := by
    intro x
    simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_add, Finset.mul_sum]; ring
  have P1 := (hsum x₁ ⟨h0₁, hd₁⟩ t1).symm.trans (split x₁)
  have P2 := (hsum x₂ ⟨h0₂, hd₂⟩ t2).symm.trans (split x₂)
  refine ⟨P1, P2, fun hsym => ?_⟩
  -- symmetric case: average the two identities
  have hcross : ∑ p, x₁ p * ∑ q, A p q * x₂ q = ∑ p, x₂ p * ∑ q, A p q * x₁ q := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym]; ring
  have ex : ∀ x : N.Flow, ∑ p, x p * ∑ q, A p q * (x₂ q - x₁ q) =
      ∑ p, x p * ∑ q, A p q * x₂ q - ∑ p, x p * ∑ q, A p q * x₁ q := by
    intro x
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [ex] at P1 P2
  linarith
