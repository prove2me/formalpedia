-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_root_guarded_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:29:11.74198+00:00
-- url     : https://prove2.me/submissions/fcc2816c-927c-40ac-8277-c39dc8421631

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
