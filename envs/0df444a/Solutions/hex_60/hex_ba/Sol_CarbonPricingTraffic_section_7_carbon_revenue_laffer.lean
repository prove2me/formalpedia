-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_carbon_revenue_laffer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:54:51.140759+00:00
-- url     : https://prove2.me/submissions/a46b4248-1553-4f85-b96c-8785f8187189

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d8.hex_27.Thm_CarbonPricingTraffic_section_6_minimum_feasible_emission

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (M : ℝ)
    (hM : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ τ x ip ∧ τ x ip ≤ M) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    let Gmin : ℝ := ∑ i, N.d i * m i
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ g0 t,
      (∀ ip, 0 < x ip → g0 ip = m ip.1) ∧ N.G1 g0 x = Gmin) ∧
    (Gmin = 0 → ∃ R : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, t * N.G1 g0 x ≤ R) ∧
    (0 < Gmin → ∀ R : ℝ, ∃ t, 0 ≤ t ∧ ∀ x ∈ N.WE1 τ g0 t, R < t * N.G1 g0 x) := by
  classical
  intro m Gmin
  have hm : ∀ ip : N.Path, m ip.1 ≤ g0 ip := fun ip => Finset.inf'_le _ (Finset.mem_univ ip.2)
  have hMin := section_6_minimum_feasible_emission N g0
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  -- the threshold
  have thr : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ g0 t,
      (∀ ip, 0 < x ip → g0 ip = m ip.1) := by
    set D := Finset.univ.filter (fun ip : N.Path => m ip.1 < g0 ip)
    rcases D.eq_empty_or_nonempty with hD | hD
    · refine ⟨0, le_rfl, fun t _ x _ ip _ => ?_⟩
      by_contra hne
      have hlt : m ip.1 < g0 ip := lt_of_le_of_ne (hm ip) (Ne.symm hne)
      have : ip ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      rw [hD] at this
      exact absurd this (Finset.notMem_empty _)
    · set δ := D.inf' hD (fun ip => g0 ip - m ip.1)
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro ip hip
        have := (Finset.mem_filter.1 hip).2
        linarith
      refine ⟨max 0 ((M + 1) / δ), le_max_left _ _, fun t ht x hx ip hip => ?_⟩
      by_contra hne
      have hlt : m ip.1 < g0 ip := lt_of_le_of_ne (hm ip) (Ne.symm hne)
      have hipD : ip ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      have hgap : δ ≤ g0 ip - m ip.1 := Finset.inf'_le _ hipD
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun p : N.P ip.1 => g0 ⟨ip.1, p⟩)
      have hW := hx.2 ip.1 ip.2 q hip
      rw [hc, hc] at hW
      have hmq : g0 ⟨ip.1, q⟩ = m ip.1 := hq.symm
      rw [hmq] at hW
      have b1 := (hM x hx.1 ⟨ip.1, q⟩).2
      have b2 := (hM x hx.1 ip).1
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have ht1 : (M + 1) / δ ≤ t := (le_max_right _ _).trans ht
      have htd : M + 1 ≤ t * δ := by rwa [div_le_iff₀ hδ] at ht1
      have : t * δ ≤ t * (g0 ip - m ip.1) := mul_le_mul_of_nonneg_left hgap ht0
      have e : ip = ⟨ip.1, ip.2⟩ := rfl
      rw [← e] at hW
      nlinarith
  obtain ⟨t₀, ht₀, hthr⟩ := thr
  have part1 : ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ g0 t,
      (∀ ip, 0 < x ip → g0 ip = m ip.1) ∧ N.G1 g0 x = Gmin := by
    intro t ht x hx
    exact ⟨hthr t ht x hx, (hMin.2.2 x hx.1).2 (hthr t ht x hx)⟩
  have hGnn : ∀ x ∈ N.feasible, 0 ≤ N.G1 g0 x := fun x hx =>
    Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 ip) (hx.1 ip)
  -- crude upper bound on emissions
  set K := ∑ ip : N.Path, g0 ip * N.d ip.1
  have hK : ∀ x ∈ N.feasible, N.G1 g0 x ≤ K := by
    intro x hx
    refine Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_left ?_ (hg0 ip)
    have hs := hx.2 ip.1
    have : x ⟨ip.1, ip.2⟩ ≤ ∑ p : N.P ip.1, x ⟨ip.1, p⟩ :=
      Finset.single_le_sum (f := fun p : N.P ip.1 => x ⟨ip.1, p⟩) (fun p _ => hx.1 _)
        (Finset.mem_univ ip.2)
    rw [hs] at this
    exact this
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 ip) (N.d_pos _).le
  refine ⟨⟨t₀, ht₀, part1⟩, fun h0 => ⟨t₀ * K, fun t ht x hx => ?_⟩, fun hpos R => ?_⟩
  · rcases le_or_gt t₀ t with h | h
    · rw [(part1 t h x hx).2, h0, mul_zero]; exact mul_nonneg ht₀ hK0
    · have h1 := hK x hx.1
      have h2 := hGnn x hx.1
      calc t * N.G1 g0 x ≤ t₀ * N.G1 g0 x := mul_le_mul_of_nonneg_right h.le h2
        _ ≤ t₀ * K := mul_le_mul_of_nonneg_left h1 ht₀
  · refine ⟨max t₀ (|R| / Gmin + 1), ht₀.trans (le_max_left _ _), fun x hx => ?_⟩
    rw [(part1 _ (le_max_left _ _) x hx).2]
    have h1 : |R| / Gmin + 1 ≤ max t₀ (|R| / Gmin + 1) := le_max_right _ _
    have h2 : (|R| / Gmin + 1) * Gmin = |R| + Gmin := by field_simp
    have h3 : (|R| / Gmin + 1) * Gmin ≤ max t₀ (|R| / Gmin + 1) * Gmin :=
      mul_le_mul_of_nonneg_right h1 hpos.le
    have h4 := le_abs_self R
    linarith
