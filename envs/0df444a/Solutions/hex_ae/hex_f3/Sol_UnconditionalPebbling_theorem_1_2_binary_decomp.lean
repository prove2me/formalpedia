-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_binary_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:05:17.928883+00:00
-- url     : https://prove2.me/submissions/e7a806d9-3da7-42ee-8fbe-fe1b9237f16d

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (k : Nat) (hk : 4 ≤ k) :
    natSum (k - 3) (fun j => 2 ^ (j + 2)) = 2 ^ (k - 1) - 4 := by
  have hgen : ∀ m, natSum m (fun j => 2 ^ (j + 2)) + 4 = 2 ^ (m + 2) := by
    intro m; induction m with
    | zero => decide
    | succ p ih =>
      simp only [natSum]
      have h1 : 2 ^ (p + 1 + 2) = 2 ^ (p + 2) + 2 ^ (p + 2) := by
        rw [show p + 1 + 2 = (p + 2) + 1 by omega, Nat.pow_succ]; omega
      omega
  have := hgen (k - 3)
  have heq : k - 3 + 2 = k - 1 := by omega
  rw [heq] at this
  omega
