-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_multi_pollutant_proportional_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:58:34.633431+00:00
-- url     : https://prove2.me/submissions/cbe2656d-3e19-4596-a15e-3dd015af85f7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map
import Theorems.hex_2b.hex_c5.Thm_CarbonPricingTraffic_section_4_3_minimal_price_strictly_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : N.Path → ℝ) (a : J → ℝ) :
    let g0 : J → N.Path → ℝ := fun j ip => a j * g ip
    (∀ l : J → ℝ, N.WE τ (Inst.constExt g0) l = N.WE1 τ g (∑ j, a j * l j)) ∧
    (∀ (j : J) (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = a j * N.G1 g x) ∧
    (ContinuousOn τ N.feasible →
      (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) →
      (∀ j, 0 < a j) → ∀ (B l₀ : J → ℝ), (∀ j, 0 ≤ l₀ j) →
      (∀ x ∈ N.WE τ (Inst.constExt g0) l₀, N.Respects (Inst.constExt g0) B x) →
      ∃ ts : ℝ, 0 ≤ ts ∧ ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
        ((∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x) ↔
          ts ≤ ∑ j, a j * l j)) := by
  intro g0
  have h1 : ∀ l : J → ℝ, N.WE τ (Inst.constExt g0) l = N.WE1 τ g (∑ j, a j * l j) := by
    intro l
    have hc : Inst.pricedCost τ (Inst.constExt g0) l =
        Inst.pricedCost τ (N.single g) (fun _ => ∑ j, a j * l j) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt, Inst.single, g0, Finset.univ_unique,
        Finset.sum_singleton, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold Inst.WE1 Inst.WE
    rw [hc]
  have h2 : ∀ (j : J) (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = a j * N.G1 g x := by
    intro j x
    simp only [Inst.totalExt, Inst.constExt, Inst.G1, g0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  refine ⟨h1, h2, fun hτ hsm ha B l₀ hl₀ hR₀ => ?_⟩
  obtain ⟨⟨xf, hWE, -⟩, -⟩ := section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm g0
  rcases isEmpty_or_nonempty J with hJ | hJ
  · refine ⟨0, le_refl _, fun l _ => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl, iff_true]
    intro x _ j
    exact (IsEmpty.false j).elim
  -- the binding budget for the common externality
  set bs : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => B j / a j) with hbs
  have hresp : ∀ x : N.Flow, N.Respects (Inst.constExt g0) B x ↔ N.G1 g x ≤ bs := by
    intro x
    rw [hbs, Finset.le_inf'_iff]
    constructor
    · intro h j _
      have := h j
      rw [h2] at this
      rw [le_div_iff₀ (ha j)]
      linarith [mul_comm (a j) (N.G1 g x)]
    · intro h j
      have := h j (Finset.mem_univ j)
      rw [le_div_iff₀ (ha j)] at this
      rw [h2]
      linarith [mul_comm (a j) (N.G1 g x)]
  have ht0 : 0 ≤ ∑ j, a j * l₀ j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (hl₀ j)
  have hB : ∃ x ∈ N.WE1 τ g (∑ j, a j * l₀ j), N.G1 g x ≤ bs := by
    refine ⟨xf l₀, ?_, ?_⟩
    · rw [← h1, hWE]; rfl
    · exact (hresp _).mp (hR₀ _ (by rw [hWE]; rfl))
  obtain ⟨ts, hts0, -, hup, hdown, -⟩ :=
    section_4_3_minimal_price_strictly_monotone N τ hτ hsm g bs _ ht0 hB
  refine ⟨ts, hts0, fun l hl => ?_⟩
  have htl : 0 ≤ ∑ j, a j * l j := Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (hl j)
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    have hx : xf l ∈ N.WE1 τ g (∑ j, a j * l j) := by rw [← h1, hWE]; rfl
    have hgt := hdown _ htl hlt (xf l) hx
    have hle := (hresp _).mp (hall _ (by rw [hWE]; rfl))
    linarith
  · intro hle x hx
    rw [h1] at hx
    exact (hresp x).mpr (hup _ hle x hx)
