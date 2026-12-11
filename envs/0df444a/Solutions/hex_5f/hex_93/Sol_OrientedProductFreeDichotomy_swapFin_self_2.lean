-- Prove2me | solution 2 for OrientedProductFreeDichotomy.swapFin_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:04:41.034429+00:00
-- url     : https://prove2.me/submissions/c228abd7-a3fd-4722-98ce-ea76d1deeb08

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_3b.hex_23.Thm_OrientedProductFreeDichotomy_ite_eq_left_of
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  dsimp [swapFin]
  by_cases hxa : x = a
  · subst hxa
    rw [ite_eq_left_of rfl]
    by_cases hba : b = x
    · subst hba; rw [ite_eq_left_of rfl]
    · rw [ite_eq_right_of hba, ite_eq_left_of rfl]
  · rw [ite_eq_right_of hxa]
    by_cases hxb : x = b
    · subst hxb; rw [ite_eq_left_of rfl, ite_eq_left_of rfl]
    · rw [ite_eq_right_of hxb, ite_eq_right_of hxa, ite_eq_right_of hxb]
