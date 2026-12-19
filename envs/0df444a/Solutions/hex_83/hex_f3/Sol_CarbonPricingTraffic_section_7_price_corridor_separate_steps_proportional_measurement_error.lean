-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_proportional_measurement_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:14:44.834407+00:00
-- url     : https://prove2.me/submissions/38177437-1bb5-4d12-9686-6540f5172d06

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_3a.hex_da.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_emission_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j) (lo hi : J → ℝ)
    (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)))
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α j * (obs k j - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j / c j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j / c j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j / c j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j / c j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by
  have hcne : ∀ j, c j ≠ 0 := fun j => (hc j).ne'
  obtain ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hcap, hexh⟩ :=
    section_7_price_corridor_separate_steps_emission_convergence N τ hτ μ hμ hsm g
      (fun j => B j / c j) lo hi hlo hlohi (fun j => α j * c j) (fun j => mul_pos (hα j) (hc j)) hαC
      xs hxs lam h0
      (fun k j => by rw [hstep k j, hobs k j]; congr 3; field_simp [hcne j])
  have hobsT : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (c j * Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    simp only [hobs]
    exact (hGt j).const_mul (c j)
  have key : ∀ j (ε : ℝ), c j * (B j / c j + ε / c j) = B j + ε := fun j ε => by
    field_simp [hcne j]
  refine ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hobsT, fun j hj ε hε => ?_,
    fun j hj ε hε => ?_⟩
  · have hε' : 0 < ε / c j := div_pos hε (hc j)
    filter_upwards [hcap j hj ε hε, hcap j hj (ε / c j) hε'] with k h1 h2
    refine ⟨h1, ?_⟩
    rw [hobs, ← key j ε]
    exact mul_le_mul_of_nonneg_left h2 (hc j).le
  · have hε' : 0 < ε / c j := div_pos hε (hc j)
    filter_upwards [hexh j hj ε hε, hexh j hj (ε / c j) hε'] with k h1 h2
    refine ⟨h1, ?_⟩
    have e : c j * (B j / c j - ε / c j) = B j - ε := by field_simp [hcne j]
    rw [hobs, ← e]
    exact mul_le_mul_of_nonneg_left h2 (hc j).le
