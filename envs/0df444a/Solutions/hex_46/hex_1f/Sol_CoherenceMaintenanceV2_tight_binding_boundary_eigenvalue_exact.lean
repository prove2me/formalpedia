-- Prove2me | solution 1 for CoherenceMaintenanceV2.tight_binding_boundary_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:50:42.921013+00:00
-- url     : https://prove2.me/submissions/480ffc6a-2195-4afc-b0a3-e91c9cfae8ce

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution (K : Nat) (hK : 1 ≤ K) :
    2 * (2 * 2 ^ K + 2 ^ (K - 1)) = 5 * 2 ^ K := by
  cases K with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega
