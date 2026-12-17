-- Prove2me | solution 1 for BKMultiUnit.balanced_reserve_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:01:48.812274+00:00
-- url     : https://prove2.me/submissions/6b7ebb2b-26d9-4d4d-95b1-6fa4d6619233

import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith

open MeasureTheory Set BKMultiUnit
open scoped ENNReal

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (r : ℝ) :
    revOPTWith n n μ r = (n : ℝ≥0∞) * (ENNReal.ofReal r * μ (Ici r)) := by
  classical
  have bound (v : Fin n → ℝ) (i : Fin n) :
      (Finset.univ.filter (fun j => v i ≤ v j)).card ≤ n := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun j => v i ≤ v j) Finset.univ)
  have hk (v : Fin n → ℝ) : kthHighest (n+1) v = 0 := by
    simp [kthHighest,fun i => (bound v i).not_gt]
  let P (i : Fin n) : Set (Fin n → ℝ) := {v | r ≤ v i}
  have hp (i : Fin n) : MeasurableSet (P i) := measurableSet_Ici.preimage (measurable_pi_apply i)
  let f (i : Fin n) := (P i).indicator (fun _ => ENNReal.ofReal r)
  have eqn (v : Fin n → ℝ) :
      ((min n (Finset.univ.filter (fun i => r ≤ v i)).card : ℕ) : ℝ≥0∞) *
      max (ENNReal.ofReal r) (kthHighest (n+1) v) = ∑ i, f i v := by
    have hb : (Finset.univ.filter (fun i => r ≤ v i)).card ≤ n := by
      simpa using Finset.card_le_card (Finset.filter_subset (fun i => r ≤ v i) Finset.univ)
    rw [min_eq_right hb,hk,max_eq_left zero_le]
    simp [f,P,indicator_apply,← Finset.sum_filter]
  unfold revOPTWith
  simp_rw [eqn]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hp i))]
  have hi (i : Fin n) : (∫⁻ v, f i v ∂Measure.pi (fun _ : Fin n => μ)) =
      ENNReal.ofReal r * μ (Ici r) := by
    simp only [f,lintegral_indicator (hp i),setLIntegral_const]
    congr 1
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).measure_preimage (s := Ici r) measurableSet_Ici.nullMeasurableSet
  change (∑ i : Fin n, ∫⁻ v, f i v ∂Measure.pi (fun _ : Fin n => μ)) = _
  simp [hi]
