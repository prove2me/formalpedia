-- Prove2me | solution 1 for PlancherelHookResolventSharp.pow4_eq_pow2_mul_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:11:26.276427+00:00
-- url     : https://prove2.me/submissions/161c58b8-804a-41b2-8ae8-e5439b103180

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (k : Nat) : 4 ^ k = 2 ^ k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ j ihj =>
    rw [Nat.pow_succ, Nat.pow_succ, ihj]
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4]
    ac_rfl
