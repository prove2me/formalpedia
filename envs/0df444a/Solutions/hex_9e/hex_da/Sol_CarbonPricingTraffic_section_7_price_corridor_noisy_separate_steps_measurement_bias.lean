-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_measurement_bias
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:12:33.465211+00:00
-- url     : https://prove2.me/submissions/fa5b355a-f043-4cfa-86a5-a30abad65625

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_aa.hex_2d.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_emission_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (b : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - b j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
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
  obtain ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hobs, hcap, hexh⟩ :=
    section_7_price_corridor_noisy_separate_steps_emission_convergence N τ hτ μ hμ hsm g
      (fun j => B j - b j) lo hi hlo hlohi w hw α hα hαC xs hxs lam h0 (fun k j => obs k j - b j)
      (fun k j => by rw [hstep k j]; congr 3; ring) hnoise
  refine ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, fun j => ?_, fun j hj ε hε => ?_,
    fun j hj ε hε => ?_⟩
  · have := (hobs j).add_const (b j)
    simpa only [sub_add_cancel] using this
  · exact (hcap j hj ε hε).mono fun k hk => ⟨hk.1, by have := hk.2; linarith⟩
  · exact (hexh j hj ε hε).mono fun k hk => ⟨hk.1, by have := hk.2; linarith⟩
