-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_root_guarded_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:24:07.743638+00:00
-- url     : https://prove2.me/submissions/f3c33109-d418-466f-b259-8e81844c851f

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      Set.Nonempty {q : Kyprianou.Ch10.Progeny.Time | psi q = 0} →
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
        Kyprianou.Ch10.Progeny.rightmostRoot psi := by
  intro psi h
  classical
  unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
  unfold Kyprianou.Ch10.Progeny.rightmostRoot
  rw [dif_pos h]
