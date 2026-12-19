-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_elastic_demand_separable_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:31:03.142553+00:00
-- url     : https://prove2.me/submissions/fae6d25b-f247-4f6a-9516-e289cfe03ca2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (t : N.Path → ℝ → ℝ)
    (ht : ∀ ip, MonotoneOn (t ip) (Set.Ici 0)) (g0 : N.Path → ℝ) (hg : ∀ ip, 0 ≤ g0 ip)
    (D : N.I → ℝ → ℝ) (hD : ∀ i, StrictAnti (D i)) (t₁ t₂ : ℝ) (h12 : t₁ ≤ t₂)
    (d₁ d₂ : N.I → ℝ) (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i) :
    let N₁ : Inst := { N with d := d₁, d_pos := h₁ }
    let N₂ : Inst := { N with d := d₂, d_pos := h₂ }
    let c : ℝ → N.Flow → N.Flow := fun s x ip => t ip (x ip) + s * g0 ip
    let π : ℝ → N.Flow → N.I → ℝ := fun s z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c s z ⟨i, p⟩)
    ∀ x y : N.Flow, N₁.IsWardrop (c t₁) x → N₂.IsWardrop (c t₂) y →
      (∀ i, d₁ i = D i (π t₁ x i)) → (∀ i, d₂ i = D i (π t₂ y i)) →
      ∀ i, d₂ i ≤ d₁ i ∧ π t₁ x i ≤ π t₂ y i := by
  intro N₁ N₂ c π x y hx hy hdx hdy i
  obtain ⟨⟨hx0, hxd⟩, hxw⟩ := hx
  obtain ⟨⟨hy0, hyd⟩, hyw⟩ := hy
  have hle : ∀ s (z : N.Flow) (p : N.P i), π s z i ≤ c s z ⟨i, p⟩ :=
    fun s z p => Finset.inf'_le _ (Finset.mem_univ p)
  have hdem : d₂ i ≤ d₁ i := by
    by_contra hcon
    push Not at hcon
    -- higher demand means a strictly lower equilibrium cost
    have hπ : π t₂ y i < π t₁ x i := by
      rw [hdx i, hdy i] at hcon
      exact (hD i).lt_iff_gt.1 hcon
    -- every path carries weakly less flow at `y` than at `x`, a used one strictly less
    have hpath : ∀ p : N.P i, y ⟨i, p⟩ ≤ x ⟨i, p⟩ := by
      intro p
      rcases (hy0 ⟨i, p⟩).lt_or_eq with hpos | hzero
      · have hyp : c t₂ y ⟨i, p⟩ = π t₂ y i :=
          le_antisymm (Finset.le_inf' _ _ fun q _ => hyw i p q hpos) (hle t₂ y p)
        by_contra hgt
        push Not at hgt
        have hmono : t ⟨i, p⟩ (x ⟨i, p⟩) ≤ t ⟨i, p⟩ (y ⟨i, p⟩) :=
          ht ⟨i, p⟩ (hx0 ⟨i, p⟩) (hy0 ⟨i, p⟩) hgt.le
        have h1 : π t₁ x i ≤ t ⟨i, p⟩ (x ⟨i, p⟩) + t₁ * g0 ⟨i, p⟩ := hle t₁ x p
        have h2 : t₁ * g0 ⟨i, p⟩ ≤ t₂ * g0 ⟨i, p⟩ :=
          mul_le_mul_of_nonneg_right h12 (hg ⟨i, p⟩)
        have h3 : c t₂ y ⟨i, p⟩ = t ⟨i, p⟩ (y ⟨i, p⟩) + t₂ * g0 ⟨i, p⟩ := rfl
        linarith
      · rw [← hzero]; exact hx0 ⟨i, p⟩
    have hsum : ∑ p : N.P i, y ⟨i, p⟩ ≤ ∑ p : N.P i, x ⟨i, p⟩ :=
      Finset.sum_le_sum fun p _ => hpath p
    have e1 : ∑ p : N.P i, x ⟨i, p⟩ = d₁ i := hxd i
    have e2 : ∑ p : N.P i, y ⟨i, p⟩ = d₂ i := hyd i
    linarith
  refine ⟨hdem, ?_⟩
  rw [hdx i, hdy i] at hdem
  exact (hD i).le_iff_ge.1 hdem
