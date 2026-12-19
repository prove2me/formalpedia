-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_equilibrium_cost_demand_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:25:41.329593+00:00
-- url     : https://prove2.me/submissions/7857b937-88d7-4b91-80a8-207265e7d4b9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (c : N.Flow → N.Flow)
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N.IsWardrop c x → N'.IsWardrop c y →
      0 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      ∀ i₀ : N.I, (∀ i, i ≠ i₀ → d' i = N.d i) → N.d i₀ < d' i₀ → π x i₀ ≤ π y i₀ := by
  intro N' π x y hx hy
  obtain ⟨⟨hx0, hxd⟩, hxw⟩ := hx
  obtain ⟨⟨hy0, hyd⟩, hyw⟩ := hy
  have hle : ∀ (z : N.Flow) i (p : N.P i), π z i ≤ c z ⟨i, p⟩ :=
    fun z i p => Finset.inf'_le _ (Finset.mem_univ p)
  -- at a Wardrop equilibrium every used path has the minimum cost
  have heq : ∀ (z : N.Flow), (∀ (i : N.I) (p q : N.P i), 0 < z ⟨i, p⟩ → c z ⟨i, p⟩ ≤ c z ⟨i, q⟩) →
      ∀ i (p : N.P i), 0 < z ⟨i, p⟩ → c z ⟨i, p⟩ = π z i := by
    intro z hw i p hp
    exact le_antisymm (Finset.le_inf' _ _ fun q _ => hw i p q hp) (hle z i p)
  -- ⟨c(z), z⟩ = ∑ π_i(z) d_i  and  ⟨c(z), w⟩ ≥ ∑ π_i(z) e_i
  have hself : ∀ (z : N.Flow) (e : N.I → ℝ), (∀ ip, 0 ≤ z ip) →
      (∀ i, ∑ p : N.P i, z ⟨i, p⟩ = e i) →
      (∀ (i : N.I) (p q : N.P i), 0 < z ⟨i, p⟩ → c z ⟨i, p⟩ ≤ c z ⟨i, q⟩) →
      ∑ ip, c z ip * z ip = ∑ i, π z i * e i := by
    intro z e hz0 hze hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hze i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases (hz0 ⟨i, p⟩).lt_or_eq with h | h
    · rw [heq z hw i p h, mul_comm]
    · rw [← h]; ring
  have hcross : ∀ (z w : N.Flow) (e : N.I → ℝ), (∀ ip, 0 ≤ w ip) →
      (∀ i, ∑ p : N.P i, w ⟨i, p⟩ = e i) →
      ∑ i, π z i * e i ≤ ∑ ip, c z ip * w ip := by
    intro z w e hw0 hwe
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hwe i, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    exact mul_le_mul_of_nonneg_right (hle z i p) (hw0 ⟨i, p⟩)
  have h1 := hself x N.d hx0 hxd hxw
  have h2 := hself y d' hy0 hyd hyw
  have h3 := hcross x y d' hy0 hyd
  have h4 := hcross y x N.d hx0 hxd
  have hm := hmon y x hy0 hx0
  have hexp : ∑ ip, (c y ip - c x ip) * (y ip - x ip) =
      ∑ ip, c y ip * y ip - ∑ ip, c y ip * x ip - ∑ ip, c x ip * y ip +
        ∑ ip, c x ip * x ip := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hgoal : ∑ i, (π y i - π x i) * (d' i - N.d i) =
      ∑ i, π y i * d' i - ∑ i, π y i * N.d i - ∑ i, π x i * d' i + ∑ i, π x i * N.d i := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have main : 0 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) := by
    rw [hgoal]; rw [hexp] at hm; linarith
  refine ⟨main, fun i₀ hother hlt => ?_⟩
  have hsingle : ∑ i, (π y i - π x i) * (d' i - N.d i) =
      (π y i₀ - π x i₀) * (d' i₀ - N.d i₀) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [hother i hi, sub_self, mul_zero]
  rw [hsingle] at main
  have hpos : 0 < d' i₀ - N.d i₀ := by linarith
  by_contra hcon
  push Not at hcon
  have : (π y i₀ - π x i₀) * (d' i₀ - N.d i₀) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
  linarith
