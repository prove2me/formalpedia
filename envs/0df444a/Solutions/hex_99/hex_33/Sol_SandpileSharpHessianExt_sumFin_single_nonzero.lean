-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_single_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:19:31.378326+00:00
-- url     : https://prove2.me/submissions/0c58e3bf-fc47-423c-8609-2595bbcea583

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq_aux : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ k : Fin n, f k
  | 0, f => by simp [sumFin]
  | n+1, f => by
    rw [Fin.sum_univ_castSucc, sumFin, sumFin_eq_aux n]
    rfl

theorem solution {n : Nat} (f : Fin n → Int) (i : Fin n)
    (hf : ∀ k, k ≠ i → f k = 0) : sumFin n f = f i := by
  rw [sumFin_eq_aux]
  exact Finset.sum_eq_single i (fun k _ hk => hf k hk) (by simp)
