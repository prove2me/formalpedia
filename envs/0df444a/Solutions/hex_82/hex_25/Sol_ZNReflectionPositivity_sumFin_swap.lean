-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:22:10.290279+00:00
-- url     : https://prove2.me/submissions/604bc5eb-73bc-42b5-89c6-dcd8f89bfc2a

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_0c.hex_75.Thm_ZNReflectionPositivity_sumFin_add
import Theorems.hex_f1.hex_b4.Thm_ZNReflectionPositivity_sumFin_zero

open ZNReflectionPositivity

theorem solution (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]
