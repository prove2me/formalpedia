-- Prove2me | solution 1 for ExPostPrivacy.cap
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:27:41.617349+00:00
-- url     : https://prove2.me/submissions/c26550ae-9fc3-487e-af06-fa4119c70b71

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy


theorem solution {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (e : Y → ℝ) (δ ε : ℝ)
    (hc : Certified adj M e δ) (h : ∀ y, e y ≤ ε) :
    ContinualCounting.IsApproxDP adj M ε δ := by
  intro x x' hx S hS
  let B := {y | fails (M x) (M x') e y}
  have hgood : ENNReal.ofReal (Real.exp (-ε)) * M x (S \ B) ≤ M x' S := by
    rw [← setLIntegral_const]
    refine le_trans (b := ∫⁻ y in S \ B, (M x').rnDeriv (M x) y ∂M x)
      (setLIntegral_mono (Measure.measurable_rnDeriv _ _) ?_)
      ((lintegral_mono_set Set.diff_subset).trans (Measure.setLIntegral_rnDeriv_le S))
    intro y hy
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (h y)))).trans
      (le_of_not_gt hy.2)
  have hmul := mul_le_mul_right hgood (ENNReal.ofReal (Real.exp ε))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hmul
  refine (measure_le_inter_add_diff (M x) S B).trans ?_
  rw [add_comm]
  exact add_le_add hmul ((measure_mono Set.inter_subset_right).trans (hc.2.2.2.2 x x' hx))
