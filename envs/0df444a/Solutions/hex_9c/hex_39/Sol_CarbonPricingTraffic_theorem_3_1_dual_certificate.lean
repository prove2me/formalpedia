-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1_dual_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:01:14.980039+00:00
-- url     : https://prove2.me/submissions/cc6f6142-b89a-4716-a410-1eabf4408831

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j) (u : N.Flow)
    (hu : u ∈ N.WE τ g lam) :
    let μ : N.I → ℝ := fun i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p => Inst.pricedCost τ g lam u ⟨i, p⟩)
    (∀ (i : N.I) (p : N.P i), -∑ j, g j u ⟨i, p⟩ * lam j + μ i ≤ τ u ⟨i, p⟩) ∧
    (∀ i : N.I, N.d i * μ i = ∑ p : N.P i, Inst.pricedCost τ g lam u ⟨i, p⟩ * u ⟨i, p⟩) ∧
    ∑ i, N.d i * μ i = ∑ ip, τ u ip * u ip + ∑ j, lam j * Inst.totalExt g j u ∧
    ∀ x ∈ N.feasible, (∀ j, ∑ ip, g j u ip * x ip ≤ Inst.totalExt g j u) →
      ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip := by
  intro μ
  obtain ⟨⟨hu0, hud⟩, hW⟩ := hu
  have hc : ∀ ip, Inst.pricedCost τ g lam u ip = τ u ip + ∑ j, lam j * g j u ip := fun ip => rfl
  have hμle : ∀ (i : N.I) (p : N.P i), μ i ≤ Inst.pricedCost τ g lam u ⟨i, p⟩ := fun i p =>
    Finset.inf'_le _ (Finset.mem_univ p)
  have hdual : ∀ (i : N.I) (p : N.P i), -∑ j, g j u ⟨i, p⟩ * lam j + μ i ≤ τ u ⟨i, p⟩ := by
    intro i p
    have := hμle i p
    rw [hc] at this
    have e : ∑ j, g j u ⟨i, p⟩ * lam j = ∑ j, lam j * g j u ⟨i, p⟩ :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  have hcomp : ∀ i : N.I, N.d i * μ i = ∑ p : N.P i, Inst.pricedCost τ g lam u ⟨i, p⟩ * u ⟨i, p⟩ := by
    intro i
    rw [← hud i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases (hu0 ⟨i, p⟩).lt_or_eq with hp | hp
    · have h1 : Inst.pricedCost τ g lam u ⟨i, p⟩ ≤ μ i :=
        Finset.le_inf' _ _ fun q _ => hW i p q hp
      rw [le_antisymm h1 (hμle i p), mul_comm]
    · rw [← hp]; ring
  have hobj : ∑ i, N.d i * μ i = ∑ ip, τ u ip * u ip + ∑ j, lam j * Inst.totalExt g j u := by
    simp only [hcomp]
    rw [← Fintype.sum_sigma (fun ip : N.Path => Inst.pricedCost τ g lam u ip * u ip)]
    simp only [hc, add_mul, Finset.sum_add_distrib, Inst.totalExt, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
  refine ⟨hdual, hcomp, hobj, fun x hx hxc => ?_⟩
  obtain ⟨hx0, hxd⟩ := hx
  have h1 : ∑ ip : N.Path, (-∑ j, g j u ip * lam j + μ ip.1) * x ip ≤ ∑ ip, τ u ip * x ip :=
    Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hdual ip.1 ip.2) (hx0 ip)
  have h2 : ∑ ip : N.Path, (-∑ j, g j u ip * lam j + μ ip.1) * x ip =
      ∑ i, N.d i * μ i - ∑ j, lam j * ∑ ip, g j u ip * x ip := by
    simp only [neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Fintype.sum_sigma (fun ip : N.Path => μ ip.1 * x ip)]
    simp only [← Finset.mul_sum, hxd]
    rw [Finset.sum_comm]
    have e1 : ∑ i, μ i * N.d i = ∑ i, N.d i * μ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e2 : ∑ y, ∑ x_1 : N.Path, g y u x_1 * lam y * x x_1 =
        ∑ y, ∑ x_1 : N.Path, lam y * (g y u x_1 * x x_1) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
    rw [e1, e2]; simp only [Finset.mul_sum, mul_assoc]; ring
  have h3 : ∑ j, lam j * ∑ ip, g j u ip * x ip ≤ ∑ j, lam j * Inst.totalExt g j u :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxc j) (hlam j)
  linarith
