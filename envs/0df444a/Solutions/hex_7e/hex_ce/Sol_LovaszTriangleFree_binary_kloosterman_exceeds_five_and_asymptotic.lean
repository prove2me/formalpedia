-- Prove2me | solution 1 for LovaszTriangleFree.binary_kloosterman_exceeds_five_and_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:45:49.263583+00:00
-- url     : https://prove2.me/submissions/f30dfe90-771b-4b13-92c0-ddff62fd77e2

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (k : Nat) (hk : 3 ≤ k) :
    5 * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2) ∧
    2 ^ k * (2 ^ (k + 1) - 1) < 2 * (2 ^ k * (2 ^ k + 2)) := by
  have hpow : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmul8 : 8 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hpow
  refine ⟨?_, ?_⟩
  · rw [h2p, Nat.mul_add]; omega
  · rw [h2p, Nat.mul_add, Nat.mul_sub]
    have h1 : 2 ^ k * (2 * 2 ^ k) = 2 * (2 ^ k * 2 ^ k) := by grind
    omega
