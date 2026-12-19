-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_demand_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:20:11.773153+00:00
-- url     : https://prove2.me/submissions/9a2c6f3a-9ace-4bde-883a-7e80525337bf

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (t : N.Path → ℝ → ℝ)
    (ht : ∀ ip, StrictMonoOn (t ip) (Set.Ici 0)) (g0 : N.Path → ℝ) (lam : ℝ)
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) (hdd : ∀ i, N.d i ≤ d' i) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let τ : N.Flow → N.Flow := fun x ip => t ip (x ip)
    (∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam, ∀ ip, x ip ≤ y ip) ∧
    ((∀ ip, 0 ≤ g0 ip) → ∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam,
      N.G1 g0 x ≤ N'.G1 g0 y) ∧
    ((∀ ip, 0 ≤ g0 ip) → ∀ B : ℝ, (N'.WE1 τ g0 lam).Nonempty →
      (∀ y ∈ N'.WE1 τ g0 lam, N'.G1 g0 y ≤ B) → ∀ x ∈ N.WE1 τ g0 lam, N.G1 g0 x ≤ B) := by
  intro N' τ
  have hc' : ∀ (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => lam) x ip = t ip (x ip) + lam * g0 ip := by
    intro x ip
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have part1 : ∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam, ∀ ip, x ip ≤ y ip := by
    intro x hx y hy ip
    obtain ⟨⟨hx0, hxd⟩, hxw⟩ := hx
    obtain ⟨⟨hy0, hyd⟩, hyw⟩ := hy
    obtain ⟨i, p⟩ := ip
    by_contra hlt
    push_neg at hlt
    have hq : ∃ q : N.P i, x ⟨i, q⟩ < y ⟨i, q⟩ := by
      by_contra hno
      push_neg at hno
      have hsum : ∑ q : N.P i, y ⟨i, q⟩ < ∑ q : N.P i, x ⟨i, q⟩ :=
        Finset.sum_lt_sum (fun q _ => hno q) ⟨p, Finset.mem_univ _, hlt⟩
      have e1 : ∑ q : N.P i, x ⟨i, q⟩ = N.d i := hxd i
      have e2 : ∑ q : N.P i, y ⟨i, q⟩ = d' i := hyd i
      linarith [hdd i]
    obtain ⟨q, hxq⟩ := hq
    have hxp : 0 < x ⟨i, p⟩ := lt_of_le_of_lt (hy0 ⟨i, p⟩) hlt
    have hyq : 0 < y ⟨i, q⟩ := lt_of_le_of_lt (hx0 ⟨i, q⟩) hxq
    have w1 := hyw i q p hyq
    have w2 := hxw i p q hxp
    rw [hc', hc'] at w2
    change Inst.pricedCost τ (N.single g0) (fun _ => lam) y ⟨i, q⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => lam) y ⟨i, p⟩ at w1
    rw [hc', hc'] at w1
    have s1 : t ⟨i, p⟩ (y ⟨i, p⟩) < t ⟨i, p⟩ (x ⟨i, p⟩) :=
      ht ⟨i, p⟩ (show (0:ℝ) ≤ y ⟨i, p⟩ from hy0 _) (show (0:ℝ) ≤ x ⟨i, p⟩ from hx0 _) hlt
    have s2 : t ⟨i, q⟩ (x ⟨i, q⟩) < t ⟨i, q⟩ (y ⟨i, q⟩) :=
      ht ⟨i, q⟩ (show (0:ℝ) ≤ x ⟨i, q⟩ from hx0 _) (show (0:ℝ) ≤ y ⟨i, q⟩ from hy0 _) hxq
    linarith
  have part2 : (∀ ip, 0 ≤ g0 ip) → ∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam,
      N.G1 g0 x ≤ N'.G1 g0 y := by
    intro hg x hx y hy
    show ∑ ip, g0 ip * x ip ≤ ∑ ip, g0 ip * y ip
    exact Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_left (part1 x hx y hy ip) (hg ip)
  refine ⟨part1, part2, fun hg B hne hB x hx => ?_⟩
  obtain ⟨y, hy⟩ := hne
  exact le_trans (part2 hg x hx y hy) (hB y hy)
