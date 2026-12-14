-- Prove2me | solution 1 for MatroidProphetKW.RankOne.upper_tail
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:44.762124+00:00
-- url     : https://prove2.me/submissions/54673b80-4b1d-4e0c-8563-51d953920c05

import Mathlib
import Definitions.hex_c6.hex_21.Def_MatroidProphetKW_RankOne_Setting

open MeasureTheory ProbabilityTheory MatroidProphetKW.RankOne

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] (X : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hnonneg : ∀ i ω, 0 ≤ X i ω) (hint : Integrable (maxX X) P) :
    thr P X ≤ ∫ x in Set.Ioi (thr P X), P.real {ω | x < maxX X ω} := by
  let T := thr P X
  have hs : Integrable (fun ω => maxX X ω - T) P := hint.sub (integrable_const T)
  calc
    thr P X = ∫ ω, maxX X ω - T ∂P := by
      rw [integral_sub hint (integrable_const T), integral_const]
      simp only [probReal_univ, one_smul, T, thr]
      ring
    _ ≤ ∫ ω, max (maxX X ω - T) 0 ∂P :=
      integral_mono hs hs.pos_part (fun ω => le_max_left _ _)
    _ = ∫ t in Set.Ioi (0 : ℝ), P.real {ω | t < max (maxX X ω - T) 0} :=
      hs.pos_part.integral_eq_integral_meas_lt
        (Filter.Eventually.of_forall fun ω => le_max_right _ _)
    _ = ∫ x in Set.Ioi T, P.real {ω | x < maxX X ω} := by
      conv_rhs =>
        rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ T]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      by_cases ht : 0 < t
      · simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left, ht, if_true,
          lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt]
      · simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left, ht, if_false]
