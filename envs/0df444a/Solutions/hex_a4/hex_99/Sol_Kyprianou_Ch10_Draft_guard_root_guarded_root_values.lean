-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_root_guarded_root_values
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:24:08.30854+00:00
-- url     : https://prove2.me/submissions/ac44d62e-f04a-4342-b86c-4c1e084180b6

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      ({q : Kyprianou.Ch10.Progeny.Time | psi q = 0} = ∅) →
      (Kyprianou.Ch10.Immigration.expNegExtended
          (Kyprianou.Ch10.Progeny.rightmostRoot psi) = 1 ∧
       Kyprianou.Ch10.Immigration.expNegExtended
          (Kyprianou.Ch10.Progeny.rightmostRootGuarded psi) = 0) := by
  intro psi h
  classical
  have hset : ((fun q : Kyprianou.Ch10.Progeny.Time =>
      (q : Kyprianou.Ch10.Progeny.Mass)) '' {q : Kyprianou.Ch10.Progeny.Time |
        psi q = 0}) = (∅ : Set Kyprianou.Ch10.Progeny.Mass) := by
    rw [h]
    simp
  have hs : sSup (∅ : Set Kyprianou.Ch10.Progeny.Mass) =
      (0 : Kyprianou.Ch10.Progeny.Mass) := by
    simp
  have hroot : Kyprianou.Ch10.Progeny.rightmostRoot psi =
      (0 : Kyprianou.Ch10.Progeny.Mass) := by
    rw [Kyprianou.Ch10.Progeny.rightmostRoot, hset, hs]
  have hguard : Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
      (⊤ : Kyprianou.Ch10.Progeny.Mass) := by
    have hne : ¬ Set.Nonempty {q : Kyprianou.Ch10.Progeny.Time | psi q = 0} := by
      intro hn
      rcases hn with ⟨q, hq⟩
      rw [h] at hq
      exact absurd hq (by simp)
    unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
    rw [dif_neg hne]
  constructor
  · rw [hroot]
    simp [Kyprianou.Ch10.Immigration.expNegExtended]
  · rw [hguard]
    simp [Kyprianou.Ch10.Immigration.expNegExtended]
