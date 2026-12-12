-- Prove2me | solution 1 for LiebMarcus.thm_fock_commutator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:39:52.314705+00:00
-- url     : https://prove2.me/submissions/f447d218-efec-48c6-be6d-8b5a4c4f431b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (q : Nat) (a : Nat → Nat) :
    sumRange (fun k => fact (k + 1) * a k) (q + 1) =
    sumRange (fun k => fact k * a k) (q + 1) +
    sumRange (fun k => k * fact k * a k) (q + 1) := by
  induction q with
  | zero =>
    simp [sumRange, fact]
  | succ m ih =>
    rw [sumRange_succ (fun k => fact (k + 1) * a k) (m + 1),
        sumRange_succ (fun k => fact k * a k) (m + 1),
        sumRange_succ (fun k => k * fact k * a k) (m + 1), ih]
    have hstep : fact (m + 2) * a (m + 1) =
        fact (m + 1) * a (m + 1) + (m + 1) * fact (m + 1) * a (m + 1) := by
      have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
      rw [hf]
      have h1 : (m + 2) * fact (m + 1) = fact (m + 1) + (m + 1) * fact (m + 1) := by
        have e : m + 2 = 1 + (m + 1) := by omega
        rw [e, Nat.add_mul, Nat.one_mul]
      rw [h1, Nat.add_mul]
    rw [hstep]
    omega
