-- Prove2me | solution 1 for Kyprianou.Ch05.positiveCumulativeIntervalMassLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:58:34.955971+00:00
-- url     : https://prove2.me/submissions/ed0b67e1-342f-4a13-8154-fbd3a262ff1f

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Positive cumulative mass convergence gives half-open interval mass convergence. -/
theorem solution {I : Type} (l : Filter I) (M : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i b, 0 < b → M i (Icc 0 b) < ⊤)
    (hfinR : ∀ b, 0 < b → R (Icc 0 b) < ⊤)
    (h : ∀ b, 0 < b → Tendsto (fun i => (M i (Icc 0 b)).toReal) l
      (nhds (R (Icc 0 b)).toReal)) (a b : Real) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (M i (Ioc a b)).toReal) l (nhds (R (Ioc a b)).toReal) := by
  have hs : Icc (0 : Real) a ⊆ Icc 0 b := Icc_subset_Icc_right hab
  have he : Icc (0 : Real) b \ Icc 0 a = Ioc a b := by
    ext t
    constructor
    · intro h
      exact ⟨lt_of_not_ge (fun ht => h.2 ⟨h.1.1,ht⟩),h.1.2⟩
    · intro ht
      exact ⟨⟨ha.le.trans ht.1.le,ht.2⟩,fun h => (not_le_of_gt ht.1) h.2⟩
  have hEq (N : Measure Real) (hN : N (Icc 0 b) < ⊤) :
      (N (Ioc a b)).toReal = (N (Icc 0 b)).toReal - (N (Icc 0 a)).toReal := by
    rw [← he,measure_sdiff hs measurableSet_Icc.nullMeasurableSet
      (ne_of_lt ((measure_mono hs).trans_lt hN)),
      ENNReal.toReal_sub_of_le (measure_mono hs) hN.ne]
  rw [hEq R (hfinR b (ha.trans_le hab))]
  apply ((h b (ha.trans_le hab)).sub (h a ha)).congr
  intro i
  exact (hEq (M i) (hfin i b (ha.trans_le hab))).symm
