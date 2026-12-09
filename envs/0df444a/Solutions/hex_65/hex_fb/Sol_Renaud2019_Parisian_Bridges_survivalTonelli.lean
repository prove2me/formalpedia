-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.survivalTonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:46.350919+00:00
-- url     : https://prove2.me/submissions/4ac877e4-9545-4b81-9f9c-3ecce444d65b

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (Q : Measure Ξ) [SFinite Q] (μ : Measure ℝ) [SFinite μ]
    (p q : ℝ) (τ : Ξ → ℝ≥0∞) (hτ : Measurable τ)
    (hs : ∀ t : ℝ≥0, Q {e : Ξ | (t : ℝ≥0∞) < τ e}
        = ENNReal.ofReal (Real.exp (-p*(negativeOccupation U t ω).toReal))) :
    (∫⁻ e, ∫⁻ t in beforeClock (τ e),
      ENNReal.ofReal (Real.exp (-q*t)) ∂μ ∂Q) =
    ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal)) ∂μ := by
  let A : Set (Ξ × ℝ) := {w | 0 ≤ w.2 ∧ ENNReal.ofReal w.2 < τ w.1}
  have hA : MeasurableSet A := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hτ.comp measurable_fst))
  let G (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hg : Measurable G := by dsimp [G]; fun_prop
  let H (e : Ξ) (t : ℝ) := A.indicator (fun w => G w.2) (e,t)
  have hH : Measurable (Function.uncurry H) := (hg.comp measurable_snd).indicator hA
  calc
    _ = ∫⁻ e, ∫⁻ t, H e t ∂μ ∂Q := by
      apply lintegral_congr
      intro e
      have hB : MeasurableSet (beforeClock (τ e)) :=
        (measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      rw [← lintegral_indicator hB]
      rfl
    _ = ∫⁻ t, ∫⁻ e, H e t ∂Q ∂μ :=
      lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ici]
      apply lintegral_congr
      intro t
      by_cases ht : 0 ≤ t
      · let B := {e : Ξ | (t.toNNReal : ℝ≥0∞) < τ e}
        have hB : MeasurableSet B := measurableSet_lt measurable_const hτ
        have hTB : ENNReal.ofReal t = (t.toNNReal : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ht]
        have heq : (fun e => H e t) = B.indicator (fun _ => G t) := by
          funext e
          by_cases h : e ∈ B <;> simp [H, A, B, Set.indicator, ht, hTB, B] at h ⊢ <;> aesop
        rw [heq, lintegral_indicator_const hB, hs]
        rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
        dsimp [G]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp [sub_eq_add_neg, neg_mul]
      · have heq : (fun e => H e t) = 0 := by
          funext e
          simp [H, A, ht]
        rw [heq, Set.indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht)]
        exact lintegral_zero
