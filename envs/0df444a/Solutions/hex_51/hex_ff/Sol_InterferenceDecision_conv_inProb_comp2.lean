-- Prove2me | solution 1 for InterferenceDecision.conv_inProb_comp2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:38.675221+00:00
-- url     : https://prove2.me/submissions/40e0de62-96d6-4004-956f-c30fb2c82b2d

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace CONVp
open InterferenceDecision

lemma probOf_nonneg {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E : Ω → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hw0 ω]

lemma probOf_le_add {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E A B : Ω → Prop)
    (h : ∀ ω, E ω → A ω ∨ B ω) : probOf w E ≤ probOf w A + probOf w B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hw0 ω
  by_cases hE : E ω
  · rcases h ω hE with hA | hB
    · by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith
    · by_cases hA : A ω <;> simp [hE, hA, hB] <;> linarith
  · by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith

end CONVp

open InterferenceDecision

theorem solution {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c d : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousAt (Function.uncurry F) (c, d))
    (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => F (f N ω) (g N ω)) (F c d) := by
  intro ε hε
  rw [Metric.continuousAt_iff] at hF
  obtain ⟨δ, hδ, hδF⟩ := hF ε hε
  have h2 : 0 < δ / 2 := by linarith
  have hsum := (hf (δ / 2) h2).add (hg (δ / 2) h2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun N => CONVp.probOf_nonneg _ (hw0 N) _) (fun N => ?_)
  refine CONVp.probOf_le_add _ (hw0 N) _ _ _ fun ω hω => ?_
  by_contra hcon
  push Not at hcon
  have hdist : dist (f N ω, g N ω) (c, d) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> linarith [hcon.1, hcon.2]
  have := hδF hdist
  rw [Real.dist_eq] at this
  simp only [Function.uncurry_apply_pair] at this
  linarith
