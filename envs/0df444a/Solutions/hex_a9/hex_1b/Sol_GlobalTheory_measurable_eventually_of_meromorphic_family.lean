-- Prove2me | solution 1 for GlobalTheory.measurable_eventually_of_meromorphic_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:46:56.35562+00:00
-- url     : https://prove2.me/submissions/bcca7af8-698b-4308-b993-00004fa8d09e

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation
import Theorems.hex_b9.hex_62.Thm_GlobalTheory_measurable_on_ball_of_measurable_near_center

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (Eis : ℂ → X → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → X → ℂ), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧ ∀ g, DifferentiableOn ℂ (Hol · g) U) →
    (∀ s : ℂ, c < s.re → Measurable (Eis s)) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, Measurable (Eis s) := by
  intro X _ Eis c hloc hright

  set O : Set ℂ := {s | ∀ᶠ t in 𝓝 s, Measurable (Eis t)} with hO
  have hOopen : IsOpen O := isOpen_setOf_eventually_nhds

  have key : ∀ s₀ ∈ closure O, ∃ ε > 0, ∀ s ∈ Metric.ball s₀ ε, s ≠ s₀ → Measurable (Eis s) := by
    intro s₀ hs₀
    obtain ⟨k, U, Hol, hU, hEq, hHol⟩ := hloc s₀
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s₃, hs₃O, hs₃⟩ := Metric.mem_closure_iff.1 hs₀ (r / 4) (by positivity)
    obtain ⟨δ, hδ, hδm⟩ := Metric.eventually_nhds_iff.1 hs₃O
    by_cases h30 : s₃ = s₀
    · subst h30
      exact ⟨δ, hδ, fun s hs _ => hδm hs⟩
    have hd30 : 0 < dist s₃ s₀ := dist_pos.2 h30
    have hHolm : ∀ s ∈ Metric.ball s₃ (min δ (min (dist s₃ s₀) (r / 4))), Measurable (Hol s) := by
      intro s hs
      rw [Metric.mem_ball] at hs
      have h1 : dist s s₃ < δ := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : dist s s₃ < dist s₃ s₀ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : dist s s₃ < r / 4 := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      have hsne : s ≠ s₀ := by
        rintro rfl; rw [dist_comm] at h2; exact lt_irrefl _ h2
      have hsU : s ∈ U := hrU (by
        rw [Metric.mem_ball]
        have := dist_triangle s s₃ s₀
        rw [dist_comm s₃ s₀] at h2
        linarith [dist_comm s₀ s₃])
      have : Hol s = fun g => (s - s₀) ^ k * Eis s g := funext (hEq s hsU hsne)
      rw [this]
      exact (hδm h1).const_mul _
    have hball : Metric.ball s₃ (3 * r / 4) ⊆ U := by
      intro z hz
      apply hrU
      rw [Metric.mem_ball] at hz ⊢
      have := dist_triangle z s₃ s₀
      have : dist s₃ s₀ < r / 4 := by rw [dist_comm]; exact hs₃
      linarith
    have hall := measurable_on_ball_of_measurable_near_center Hol s₃ (3 * r / 4) _
      (lt_min hδ (lt_min hd30 (by positivity))) (fun g => (hHol g).mono hball) hHolm
    refine ⟨r / 2, by positivity, fun s hs hne => ?_⟩
    have hsb : s ∈ Metric.ball s₃ (3 * r / 4) := by
      rw [Metric.mem_ball] at hs ⊢
      have := dist_triangle s s₀ s₃
      linarith
    have hsU : s ∈ U := hball hsb
    have hk : (s - s₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
    have : Eis s = fun g => Hol s g / (s - s₀) ^ k := funext fun g => by
      rw [hEq s hsU hne g]; field_simp
    rw [this]
    exact (hall s hsb).div_const _

  have hCopen : IsOpen (closure O) := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨ε, hε, hm⟩ := key s₀ hs₀
    refine ⟨ε, hε, fun s hs => ?_⟩
    by_cases hss : s = s₀
    · rw [hss]; exact hs₀
    · apply subset_closure
      show ∀ᶠ t in 𝓝 s, Measurable (Eis t)
      have h1 : ∀ᶠ t in 𝓝 s, t ∈ Metric.ball s₀ ε := Metric.isOpen_ball.mem_nhds hs
      have h2 : ∀ᶠ t in 𝓝 s, t ≠ s₀ := isOpen_ne.mem_nhds hss
      filter_upwards [h1, h2] with t ht1 ht2 using hm t ht1 ht2
  have hne : (closure O).Nonempty := by
    refine ⟨((c + 1 : ℝ) : ℂ), subset_closure ?_⟩
    show ∀ᶠ t in 𝓝 ((c + 1 : ℝ) : ℂ), Measurable (Eis t)
    have : IsOpen {t : ℂ | c < t.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [this.mem_nhds (by simp)] with t ht using hright t ht
  have huniv : closure O = Set.univ := IsClopen.eq_univ ⟨isClosed_closure, hCopen⟩ hne
  intro s₀
  obtain ⟨ε, hε, hm⟩ := key s₀ (huniv ▸ Set.mem_univ s₀)
  have h1 : ∀ᶠ t in 𝓝[≠] s₀, t ∈ Metric.ball s₀ ε :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hε)
  filter_upwards [h1, self_mem_nhdsWithin] with t ht1 ht2 using hm t ht1 ht2
end GlobalTheory
