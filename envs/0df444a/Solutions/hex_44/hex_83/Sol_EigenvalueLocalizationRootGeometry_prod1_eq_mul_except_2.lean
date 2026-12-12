-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prod1_eq_mul_except
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:09:28.462557+00:00
-- url     : https://prove2.me/submissions/49fca196-04fa-47e6-b6f8-52ab3b00d292

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_c4.hex_e5.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_except_lt

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i : Nat) :
    ∀ m : Nat, 1 ≤ i → i ≤ m → prod1 x m = x i * prodExcept x i m
  | 0, _, h => by omega
  | t + 1, hi1, hit => by
    rw [prod1, prodExcept]
    by_cases hti : t + 1 = i
    · subst hti
      simp only [↓reduceIte, ← prod1_eq_except_lt x (t + 1) t (by omega)]; grind
    · simp only [hti, ↓reduceIte, solution x i t hi1 (by omega)]; grind
