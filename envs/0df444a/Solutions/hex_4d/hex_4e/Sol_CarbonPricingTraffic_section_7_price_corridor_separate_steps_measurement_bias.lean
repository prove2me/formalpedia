-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_measurement_bias
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:08:52.948009+00:00
-- url     : https://prove2.me/submissions/077289ba-297e-41e0-b8c5-73f1a4db7a6a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_3a.hex_da.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_emission_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (b : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α j * (obs k j - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j - b j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j - b j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j - b j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - b j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by
  obtain ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hcap, hexh⟩ :=
    section_7_price_corridor_separate_steps_emission_convergence N τ hτ μ hμ hsm g
      (fun j => B j - b j) lo hi hlo hlohi α hα hαC xs hxs lam h0
      (fun k j => by rw [hstep k j, hobs k j]; congr 3; ring)
  have hobsT : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xb + b j)) := by
    intro j
    simp only [hobs]
    exact (hGt j).add_const (b j)
  refine ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hobsT, fun j hj ε hε => ?_,
    fun j hj ε hε => ?_⟩
  · exact (hcap j hj ε hε).mono fun k hk => ⟨hk, by rw [hobs]; linarith⟩
  · exact (hexh j hj ε hε).mono fun k hk => ⟨hk, by rw [hobs]; linarith⟩
