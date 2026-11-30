-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.one_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:58.660079+00:00
-- url     : https://prove2.me/submissions/e76b22eb-cc70-4341-b68f-1423b1826869

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution {f g : ℂ → ℂ} {ρ m M : ℝ} {d : ℕ} (hρ : 0 < ρ) (hm : 0 < m)
    (hf : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ f z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ g z)
    (hgm : ∀ z ∈ sphere (0 : ℂ) ρ, m ≤ ‖g z‖) (hfM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hz : ∀ z ∈ closedBall (0 : ℂ) ρ, g z = 0 → f z = 0 ∧ analyticOrderAt g z ≤ d) :
    ‖f 0‖ ^ (d + 1) ≤ M ^ (d + 1) / m * ‖g 0‖ := by
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := by simp [hρ.le]
  have hQ : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ (fun w => f w ^ (d + 1) / g w) z := by
    intro z hzm
    by_cases h0 : g z = 0
    · obtain ⟨hf0, hord⟩ := hz z hzm h0
      have hne : analyticOrderAt g z ≠ ⊤ := ne_top_of_le_ne_top (by simp) hord
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have hkd : k ≤ d := by
        rw [← hk] at hord
        exact_mod_cast hord
      obtain ⟨h, hh, hh0, eh⟩ := (hg z hzm).analyticOrderAt_eq_natCast.1 hk.symm
      obtain ⟨u, hu, eu⟩ := (natCast_le_analyticOrderAt (hf z hzm) (n := 1)).1
        ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z hzm)).2 (fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hf0))
      obtain ⟨n, hn⟩ : ∃ n, d + 1 = (n + 1) + k := ⟨d - k, by omega⟩
      have ha : AnalyticAt ℂ (fun w => (w - z) ^ (n + 1) * (u w ^ (d + 1) / h w)) z := by
        have h1 : AnalyticAt ℂ (fun w => u w ^ (d + 1) / h w) z := (hu.fun_pow _).fun_div hh hh0
        have h2 : AnalyticAt ℂ (fun w : ℂ => (w - z) ^ (n + 1)) z := by fun_prop
        exact h2.fun_mul h1
      refine ha.congr ?_
      filter_upwards [eh, eu, hh.continuousAt.eventually_ne hh0] with w e1 e2 e3
      by_cases hw : w = z
      · subst hw
        simp [h0]
      · have hwz : w - z ≠ 0 := sub_ne_zero.2 hw
        rw [e1, e2, smul_eq_mul, smul_eq_mul, pow_one, mul_pow, hn]
        field_simp
        ring
    · exact ((hf z hzm).fun_pow _).fun_div (hg z hzm) h0
  have hdiff : DiffContOnCl ℂ (fun w => f w ^ (d + 1) / g w) (ball (0 : ℂ) ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ.ne']
    exact fun z hzm => (hQ z hzm).differentiableAt.differentiableWithinAt
  have hbd : ∀ z ∈ frontier (ball (0 : ℂ) ρ), ‖f z ^ (d + 1) / g z‖ ≤ M ^ (d + 1) / m := by
    intro z hzm
    rw [frontier_ball _ hρ.ne'] at hzm
    rw [norm_div, norm_pow]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hfM z hzm)
    exact div_le_div₀ (pow_nonneg hM _) (pow_le_pow_left₀ (norm_nonneg _) (hfM z hzm) _) hm
      (hgm z hzm)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbd
    (subset_closure (mem_ball_self hρ))
  by_cases h0 : g 0 = 0
  · simp [(hz 0 h0mem h0).1, h0]
  · have hpos : 0 < ‖g 0‖ := norm_pos_iff.2 h0
    rw [norm_div, norm_pow, div_le_iff₀ hpos] at hmax
    exact hmax
end GlobalTheory.CompanionTheory.Loj
