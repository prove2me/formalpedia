-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_demand_stability_strongly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:31.662297+00:00
-- url     : https://prove2.me/submissions/d705890c-036f-47e7-9896-35b27be957cd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (c : N.Flow → N.Flow)
    (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) (g0 : N.Path → ℝ) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N.IsWardrop c x → N'.IsWardrop c y →
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      μ * (N.G1 g0 x - N'.G1 g0 y) ^ 2 ≤
        (∑ ip, g0 ip ^ 2) * ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      ((∀ i, d' i = N.d i) → x = y) := by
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
  have hm := hsm x y hx0 hy0
  have hexp : ∑ ip, (c x ip - c y ip) * (x ip - y ip) =
      ∑ ip, c y ip * y ip - ∑ ip, c y ip * x ip - ∑ ip, c x ip * y ip +
        ∑ ip, c x ip * x ip := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hgoal : ∑ i, (π y i - π x i) * (d' i - N.d i) =
      ∑ i, π y i * d' i - ∑ i, π y i * N.d i - ∑ i, π x i * d' i + ∑ i, π x i * N.d i := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have main : μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) := by
    rw [hgoal]; rw [hexp] at hm; linarith
  have hsq : 0 ≤ ∑ ip, g0 ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hG : (N.G1 g0 x - N'.G1 g0 y) ^ 2 ≤ (∑ ip, g0 ip ^ 2) * ∑ ip, (x ip - y ip) ^ 2 := by
    have e : N.G1 g0 x - N'.G1 g0 y = ∑ ip, g0 ip * (x ip - y ip) := by
      show ∑ ip, g0 ip * x ip - ∑ ip, g0 ip * y ip = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    rw [e]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨main, ?_, fun hdd => ?_⟩
  · calc μ * (N.G1 g0 x - N'.G1 g0 y) ^ 2
        ≤ μ * ((∑ ip, g0 ip ^ 2) * ∑ ip, (x ip - y ip) ^ 2) :=
          mul_le_mul_of_nonneg_left hG hμ.le
      _ = (∑ ip, g0 ip ^ 2) * (μ * ∑ ip, (x ip - y ip) ^ 2) := by ring
      _ ≤ (∑ ip, g0 ip ^ 2) * ∑ i, (π y i - π x i) * (d' i - N.d i) :=
          mul_le_mul_of_nonneg_left main hsq
  · have hz : ∑ i, (π y i - π x i) * (d' i - N.d i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hdd i, sub_self, mul_zero]
    rw [hz] at main
    have hs0 : ∑ ip, (x ip - y ip) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ ip, (x ip - y ip) ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
      nlinarith
    funext ip
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg (x ip - y ip))).1 hs0 ip
      (Finset.mem_univ ip)
    nlinarith [sq_nonneg (x ip - y ip)]
