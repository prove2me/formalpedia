-- Prove2me | solution 1 for ADMFormalism.normal_observer
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:37:06.024551+00:00
-- url     : https://prove2.me/submissions/8720b005-c76a-4509-b6d2-c3646199cf61

import Mathlib
import Definitions.hex_7a.hex_57.Def_ADMFormalism

set_option autoImplicit false

theorem solution (D : ADMFormalism.ADMData) (t : ℝ) (x : ADMFormalism.Spc3) :
    ADMFormalism.admForm D t x (ADMFormalism.normalVec D t x) (ADMFormalism.normalVec D t x) = -1
    ∧ ∀ v : ADMFormalism.Spc4, v.1 = 0 →
        ADMFormalism.admForm D t x (ADMFormalism.normalVec D t x) v = 0 := by
  have hN : D.N t x ≠ 0 := ne_of_gt (D.hN t x)
  have cancelled (i : Fin 3) :
      -(D.ns t x i) / D.N t x + D.ns t x i * (1 / D.N t x) = 0 := by
    rw [mul_one_div, neg_div, neg_add_cancel]
  constructor
  · simp only [ADMFormalism.admForm, ADMFormalism.normalVec, cancelled, mul_zero,
      Finset.sum_const_zero, add_zero]
    field_simp [hN]
  · intro v hv
    simp only [ADMFormalism.admForm, ADMFormalism.normalVec, cancelled, hv, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
