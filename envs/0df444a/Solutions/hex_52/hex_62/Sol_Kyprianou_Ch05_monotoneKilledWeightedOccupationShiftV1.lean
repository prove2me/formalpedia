-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneKilledWeightedOccupationShiftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:24.687831+00:00
-- url     : https://prove2.me/submissions/b92505d8-8c7f-4d26-acc4-a5749f6fb536

import Mathlib
import Theorems.hex_93.hex_06.Thm_Kyprianou_Ch05_monotoneStrictPassageWeightedOccupationV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    (f : NNReal → ℝ) (hm : Monotone f) (x : ℝ) (hx : 0 ≤ x) (hz : f 0 = 0)
    (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t}))
    (g : ℝ → ENNReal) :
    (∫⁻ t in Ici (0 : ℝ), if x < f t.toNNReal ∧
        (t.toNNReal : ENNReal) < e then g t else 0 ∂volume) =
      if T < e then ∫⁻ r in Ioi (0 : ℝ),
        if ((T.toNNReal + r.toNNReal : NNReal) : ENNReal) < e
        then g (T.toReal + r) else 0 ∂volume else 0 := by
  classical
  let G : ℝ → ENNReal := fun t => if (t.toNNReal : ENNReal) < e then g t else 0
  have heq : (∫⁻ t in Ici (0 : ℝ), if x < f t.toNNReal ∧
      (t.toNNReal : ENNReal) < e then g t else 0 ∂volume) =
      ∫⁻ t in Ici (0 : ℝ), if x < f t.toNNReal then G t else 0 ∂volume := by
    apply lintegral_congr
    intro t
    by_cases h : x < f t.toNNReal <;> simp [G,h]
  rw [heq, monotoneStrictPassageWeightedOccupationV1 f hm x hx hz T hT G]
  by_cases ht : T < e
  · have ht' : T ≠ ⊤ := ne_top_of_lt ht
    rw [if_pos ht, if_pos ht']
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rw [← lintegral_add_left_eq_self ((Ioi T.toReal).indicator G) T.toReal]
    apply lintegral_congr
    intro r
    by_cases hr : 0 < r
    · have hmem : T.toReal + r ∈ Ioi T.toReal := by simpa using hr
      have hnn : (T.toReal + r).toNNReal = T.toNNReal + r.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (add_nonneg ENNReal.toReal_nonneg hr.le),
          NNReal.coe_add, Real.coe_toNNReal _ hr.le]
        rfl
      have hrmem : r ∈ Ioi (0 : ℝ) := hr
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hrmem, G, hnn] <;> rfl
    · have hmem : T.toReal + r ∉ Ioi T.toReal := by simpa using hr
      have hrmem : r ∉ Ioi (0 : ℝ) := hr
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hrmem]
  · rw [if_neg ht]
    by_cases htop : T = ⊤
    · simp [htop]
    · rw [if_pos htop]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hpos : 0 ≤ t := ENNReal.toReal_nonneg.trans (le_of_lt ht')
      have hlt : T < (t.toNNReal : ENNReal) := by
        apply (ENNReal.toReal_lt_toReal htop ENNReal.coe_ne_top).mp
        rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ hpos]
      have hn : ¬ (t.toNNReal : ENNReal) < e :=
        not_lt_of_ge ((le_of_not_gt ht).trans hlt.le)
      simp [G,hn]
