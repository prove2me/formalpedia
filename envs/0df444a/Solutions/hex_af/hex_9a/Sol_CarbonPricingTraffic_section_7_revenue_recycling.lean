-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_revenue_recycling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:17:00.594432+00:00
-- url     : https://prove2.me/submissions/1a4bb3fb-c779-41a8-8683-8af344105105

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ)
    (x : N.Flow) (hx : x ∈ N.WE1 τ g0 lam) :
    let π : N.I → ℝ := fun i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩)
    let t : N.I → ℝ := fun i => (∑ p : N.P i, τ x ⟨i, p⟩ * x ⟨i, p⟩) / N.d i
    let e : N.I → ℝ := fun i => (∑ p : N.P i, g0 ⟨i, p⟩ * x ⟨i, p⟩) / N.d i
    let ebar : ℝ := N.G1 g0 x / ∑ i, N.d i
    (∀ i, π i = t i + lam * e i) ∧
    (∀ i, π i - lam * ebar = t i + lam * (e i - ebar)) ∧
    ∑ i, N.d i * (π i - lam * ebar) = ∑ ip, τ x ip * x ip := by
  intro π t e ebar
  have hc : ∀ (y : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => lam) y ip = τ y ip + lam * g0 ip := by
    intro y ip
    simp [Inst.pricedCost, Inst.single]
  have hd : ∀ i, 0 < N.d i := N.d_pos
  -- d_i π_i = ∑_p (τ + λ g) x
  have key : ∀ i, N.d i * π i = ∑ p : N.P i, (τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩) * x ⟨i, p⟩ := by
    intro i
    have hle : ∀ p : N.P i, π i ≤ τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩ := fun p =>
      Finset.inf'_le _ (Finset.mem_univ p)
    obtain ⟨p0, -, hp0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : N.P i => τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩)
    rw [← hx.1.2 i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases (hx.1.1 ⟨i, p⟩).lt_or_eq with hpos | hzero
    · have w := hx.2 i p p0 hpos
      rw [hc, hc] at w
      have : π i = τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩ := by
        apply le_antisymm (hle p)
        have : π i = τ x ⟨i, p0⟩ + lam * g0 ⟨i, p0⟩ := hp0
        linarith
      rw [this]; ring
    · rw [← hzero]; ring
  have p1 : ∀ i, π i = t i + lam * e i := by
    intro i
    have h := key i
    have hne : N.d i ≠ 0 := (hd i).ne'
    simp only [t, e]
    field_simp
    rw [mul_comm, h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  refine ⟨p1, fun i => by rw [p1 i]; ring, ?_⟩
  rcases isEmpty_or_nonempty N.I with hI | hI
  · rw [Fintype.sum_sigma]; simp
  have hD : 0 < ∑ i, N.d i := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  have e1 : ∑ i, N.d i * (π i - lam * ebar) = ∑ i, N.d i * π i - lam * N.G1 g0 x := by
    rw [Finset.sum_congr rfl fun i _ => mul_sub (N.d i) (π i) (lam * ebar), Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    simp only [ebar]
    field_simp
  rw [e1]
  simp_rw [key]
  have hs : ∑ i, ∑ p : N.P i, (τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩) * x ⟨i, p⟩ =
      ∑ ip : N.Path, (τ x ip + lam * g0 ip) * x ip :=
    (Fintype.sum_sigma (fun ip : N.Path => (τ x ip + lam * g0 ip) * x ip)).symm
  rw [hs]
  simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ip _ => ?_
  ring
