-- Prove2me | solution 1 for Kyprianou.Ch03.prod_threshold_outer_sectionV1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:33.095754+00:00
-- url     : https://prove2.me/submissions/6faac7da-1dfd-413a-845f-94576d483f02

import Theorems.hex_c9.hex_96.Thm_Kyprianou_Ch03_prod_expClock_sectionLIntegralV1
import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem _root_.solution
    {Omega OmegaE : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaE]
    (P : Measure Omega) (Q : Measure OmegaE)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (tau : Omega → WithTop NNReal) (htau : Measurable tau)
    (e : OmegaE → NNReal) :
    (P.prod Q) {z : Omega × OmegaE | tau z.1 < (e z.2 : WithTop NNReal)} =
      ∫⁻ w, Q {z : OmegaE | tau w < (e z : WithTop NNReal)} ∂P := by
  first | exact (_root_.Kyprianou.Ch03.prod_expClock_sectionLIntegralV1 P Q tau htau e) | apply _root_.Kyprianou.Ch03.prod_expClock_sectionLIntegralV1 <;> assumption
