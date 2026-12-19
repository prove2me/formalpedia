-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_interior_separate_steps_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:36:09.58454+00:00
-- url     : https://prove2.me/submissions/7a300a74-b0c7-4aa6-92b8-de8229939c01

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_61.hex_41.Thm_CarbonPricingTraffic_section_7_interior_weighted_strong_emission_response
import Theorems.hex_22.hex_68.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 < Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (γ : ℝ) (hγ : 0 ≤ γ)
    (hid : ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2 / w j) ≤ Real.sqrt (∑ ip, (∑ j, v j * g j ip - θ ip.1) ^ 2))
    (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (hxspos : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → ∀ ip, 0 < xs l ip)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls) (hxstarpos : ∀ ip, 0 < xstar ip)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hακ : α * (μ * γ ^ 2 / Lτ ^ 2) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ μ * γ ^ 2 / Lτ ^ 2 * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      (1 - α * (μ * γ ^ 2 / Lτ ^ 2)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  have hL2 : 0 < Lτ ^ 2 := by positivity
  have hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(μ * γ ^ 2 / Lτ ^ 2 * ∑ j, (l j - ls j) ^ 2 / w j) := by
    intro l hl
    have h := section_7_interior_weighted_strong_emission_response N τ μ hμ hsm Lτ hLτ g w hw γ hγ hid l ls
      (xs l) xstar (hxs l hl) hxstar (hxspos l hl) hxstarpos
    rw [show -(μ * γ ^ 2 / Lτ ^ 2 * ∑ j, (l j - ls j) ^ 2 / w j) =
      -(μ * γ ^ 2 * ∑ j, (l j - ls j) ^ 2 / w j) / Lτ ^ 2 by ring, le_div_iff₀ hL2]
    linarith
  exact section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls hls xstar
    hxstar hB hcs (μ * γ ^ 2 / Lτ ^ 2) hκ α hα hακ hαC lam h0 hstep
