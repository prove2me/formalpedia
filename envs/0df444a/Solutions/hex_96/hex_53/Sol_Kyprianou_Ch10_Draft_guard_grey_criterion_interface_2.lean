-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_grey_criterion_interface
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:15.852135+00:00
-- url     : https://prove2.me/submissions/9db5330a-8fb2-4869-938f-e18d969d19aa

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.GreyNearZeroDivergence T ↔
        ∀ delta : Kyprianou.Ch10.Time, 0 < delta →
          (∫⁻ s in Set.Ioc (0 : ℝ) (delta : ℝ),
            Kyprianou.Ch10.reciprocalAbsMechanism T (Real.toNNReal s) ∂ (volume : Measure ℝ)) = ⊤ := by
  intro T
  simp [Kyprianou.Ch10.GreyNearZeroDivergence]
