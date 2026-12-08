-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_quit_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:31:31.324697+00:00
-- url     : https://prove2.me/submissions/39ab9dcb-ce2f-48e3-8025-3e033a954a50

import Mathlib
import Theorems.hex_13.hex_25.Thm_DynPrincipalAgent_HJB_lemma_4_7_event_inclusion
import Theorems.hex_79.hex_b9.Thm_DynPrincipalAgent_HJB_lemma_4_7_girsanov_small_ball

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | t + δ < M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω}
      ≤ ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀)
          + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) := by
  have hK : 0 ≤ 1 + M.Λ₁ + 2 * M.Λ₀ := by
    have := h31.Λ₁_pos; have := hM.Λ₀_ge_one; linarith
  have hδT : (t : ℝ) + δ ≤ M.T := by exact_mod_cast htδ
  refine le_trans (measure_mono ?_)
    (lemma_4_7_girsanov_small_ball M θ hM S t δ hδ hδ1 htδ I hI _ hK)
  intro ω hω
  simp only [mem_setOf_eq] at hω ⊢
  have hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      0 < M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω - M.Lund θ s := by
    intro s hts hsδ
    by_contra hneg
    push_neg at hneg
    have hsT : s ≤ M.T := by
      have : (s : ℝ) ≤ M.T := hsδ.trans hδT
      exact_mod_cast this
    have hle : M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω ≤ s :=
      hittingBtwn_le_of_mem hts hsT (mem_Iic.2 hneg)
    have h2 : t + δ < s := lt_of_lt_of_le hω hle
    have h3 : (s : ℝ≥0) ≤ t + δ := by
      have : (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ) := by push_cast; exact hsδ
      exact_mod_cast this
    exact absurd h3 (not_le.2 h2)
  intro s hs
  exact lemma_4_7_event_inclusion M θ hM h31 t δ x hx hδT S.B ω hpos s hs.1
    (by have := hs.2; exact_mod_cast this)

