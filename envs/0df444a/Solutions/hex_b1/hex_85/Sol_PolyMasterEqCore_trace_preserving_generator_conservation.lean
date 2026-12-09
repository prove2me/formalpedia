-- Prove2me | solution 1 for PolyMasterEqCore.trace_preserving_generator_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:04:49.804036+00:00
-- url     : https://prove2.me/submissions/99ead7de-3859-489a-ae02-02f56457318e

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
import Theorems.hex_b7.hex_16.Thm_PolyMasterEqCore_sumFin_comm
import Theorems.hex_60.hex_95.Thm_PolyMasterEqCore_sumFin_mul_left

open PolyMasterEqCore

theorem solution {n : Nat} (G : Fin n → Fin n → Int)
    (hcol : ∀ j : Fin n, sumFin (fun i : Fin n => G i j) = 1)
    (rho : Fin n → Int) (k : Nat) :
    sumFin (matIter G k rho) = sumFin rho := by
  have h1step : ∀ v : Fin n → Int, sumFin (matStep G v) = sumFin v := by
    intro v
    unfold matStep
    rw [sumFin_comm]
    congr 1; funext j
    have hmul : sumFin (fun i : Fin n => G i j * v j) = v j * sumFin (fun i : Fin n => G i j) := by
      rw [← sumFin_mul_left]
      congr 1; funext i; exact Int.mul_comm (G i j) (v j)
    rw [hmul, hcol j, Int.mul_one]
  induction k with
  | zero => rfl
  | succ k ih => unfold matIter; rw [h1step, ih]
