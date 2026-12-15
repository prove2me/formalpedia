-- Prove2me | solution 1 for LangtonsAnt.run_col_of_not_visited
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:24.513095+00:00
-- url     : https://prove2.me/submissions/dbf4efdf-95de-4649-8eca-5bed19ff73eb

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution :
    ∀ (k : Nat) (σ : State) (z : Cell), (∀ i, i < k → (run i σ).pos ≠ z) → (run k σ).col z = σ.col z
| 0, _, _, _ => rfl
  | k + 1, σ, z, h => by
    have h0 : σ.pos ≠ z := h 0 (by omega)
    have hk : ∀ i, i < k → (run i (step σ)).pos ≠ z := fun i hi => h (i + 1) (by omega)
    rw [run_succ, solution k (step σ) z hk, step_col, if_neg (Ne.symm h0)]
