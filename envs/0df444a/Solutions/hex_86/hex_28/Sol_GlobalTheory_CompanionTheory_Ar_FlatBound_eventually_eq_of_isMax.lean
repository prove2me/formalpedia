-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.eventually_eq_of_isMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:26:09.317649+00:00
-- url     : https://prove2.me/submissions/6a60edcd-a166-451a-9a30-882fdae27643

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_harmonicOnNhd_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution {n : ℕ} {φ : (Fin n → ℂ) → ℝ} {O : Set (Fin n → ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hl : ∀ z ∈ O, ∀ w, levi φ z w = 0) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ O)
    (hmax : ∀ z ∈ O, φ z ≤ φ z₀) : ∀ᶠ z in 𝓝 z₀, φ z = φ z₀ := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  set e : Fin n → ℂ := z - z₀ with he
  by_cases he0 : e = 0
  · rw [sub_eq_zero.1 he0]
  have hepos : 0 < ‖e‖ := norm_pos_iff.2 he0
  have hlt : ‖e‖ < r := by simpa [he, dist_eq_norm] using hz
  set R : ℝ := r / ‖e‖ with hR
  have hR1 : 1 < R := (one_lt_div hepos).2 hlt
  have hsub : Metric.ball (0 : ℂ) R ⊆ (fun t : ℂ => z₀ + t • e) ⁻¹' O := by
    intro t ht
    apply hrO
    have ht' : ‖t‖ < R := by simpa using ht
    have : ‖t‖ * ‖e‖ < r := (lt_div_iff₀ hepos).1 ht'
    simpa [dist_eq_norm, norm_smul] using this
  have hh := (harmonicOnNhd_line hO hφ hl z₀ e).mono hsub
  obtain ⟨F, hF, hre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hh
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR1
  have hnorm : ∀ t ∈ Metric.ball (0 : ℂ) R, ‖Complex.exp (F t)‖ = Real.exp (φ (z₀ + t • e)) :=
    fun t ht => by
      rw [Complex.norm_exp]
      exact congrArg Real.exp (hre ht)
  have hdiff : DifferentiableOn ℂ (fun t => Complex.exp (F t)) (Metric.ball (0 : ℂ) R) :=
    fun t ht => (hF t ht).differentiableAt.cexp.differentiableWithinAt
  have hM : IsMaxOn (norm ∘ fun t => Complex.exp (F t)) (Metric.ball (0 : ℂ) R) 0 := by
    intro t ht
    simp only [Set.mem_setOf_eq, Function.comp_apply]
    rw [hnorm t ht, hnorm 0 h0]
    simpa using hmax _ (hsub ht)
  have hEq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) R).isPreconnected Metric.isOpen_ball hdiff h0 hM h1
  simp only [Function.comp_apply, Function.const_apply] at hEq
  rw [hnorm 1 h1, hnorm 0 h0] at hEq
  have := Real.exp_injective hEq
  simpa [he] using this
end GlobalTheory.CompanionTheory.Ar.FlatBound
