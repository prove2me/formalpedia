-- Prove2me | solution 2 for AvramDividend.Classical.generatorIntegrand_continuousAt_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:27.713136+00:00
-- url     : https://prove2.me/submissions/391b2c28-5104-44cc-aded-dd35a9c7f481

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
theorem solution
    (W : ℝ → ℝ) (x y : ℝ)
    (hWx : ContinuousAt W x)
    (hWxy : ContinuousAt W (x + y))
    (hderiv : ContinuousAt (deriv W) x) :
    ContinuousAt
      (fun z : ℝ => SpectrallyNegativeLevy.generatorIntegrand W z y) x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold SpectrallyNegativeLevy.generatorIntegrand; first | fun_prop | continuity | measurability | simp_all | aesop)
