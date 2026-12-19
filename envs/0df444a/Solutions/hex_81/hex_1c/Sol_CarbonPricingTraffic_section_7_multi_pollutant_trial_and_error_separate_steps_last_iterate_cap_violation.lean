-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_cap_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:09:38.798213+00:00
-- url     : https://prove2.me/submissions/c84c93a4-d2f2-4fd1-a994-95942c88a532

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c9.hex_de.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_residual_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * α ^ 2 * ∑ j, w j * (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) ^ 2 ≤
      2 * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  intro n
  have hrate := section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_residual_rate N τ μ hμ hsm g B w hw xs hxs ls hls xstar hxstar hB hcs α hα hαC lam h0 hstep n
  have hj : ∀ j, α ^ 2 * (w j * (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) ^ 2) ≤
      (lam (n + 1) j - lam n j) ^ 2 / w j := by
    intro j
    have hwj := hw j
    set e := Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j with he
    rw [le_div_iff₀ hwj]
    rcases le_total e 0 with h | h
    · rw [max_eq_left h]
      have : 0 ≤ (lam (n + 1) j - lam n j) ^ 2 := sq_nonneg _
      nlinarith
    · rw [max_eq_right h]
      have hpos : 0 ≤ lam n j + α * w j * e :=
        add_nonneg (hnn n j) (mul_nonneg (mul_nonneg hα.le hwj.le) h)
      have hs : lam (n + 1) j - lam n j = α * w j * e := by
        rw [hstep n j, ← he, max_eq_right hpos]; ring
      rw [hs]
      ring_nf
      exact le_refl _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [← Finset.mul_sum] at hsum
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hsum hn
  calc ((n : ℝ) + 1) * α ^ 2 * _ = ((n : ℝ) + 1) * (α ^ 2 * _) := by ring
    _ ≤ _ := this
    _ ≤ _ := hrate
