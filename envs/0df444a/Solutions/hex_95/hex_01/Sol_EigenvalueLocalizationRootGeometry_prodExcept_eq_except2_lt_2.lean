-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prodExcept_eq_except2_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:09:45.110048+00:00
-- url     : https://prove2.me/submissions/5b891cfb-fe01-413a-af6d-a8f967d37e22

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) :
    ∀ m : Nat, m < j → prodExcept x i m = prodExcept2 x i j m
  | 0, _ => rfl
  | t + 1, hm => by
    rw [prodExcept, prodExcept2, solution x i j t (by omega)]
    have hnj : t + 1 ≠ j := by omega
    by_cases hti : t + 1 = i
    · simp only [hti, true_or, ↓reduceIte]
    · simp only [hti, hnj, or_self, ↓reduceIte]
