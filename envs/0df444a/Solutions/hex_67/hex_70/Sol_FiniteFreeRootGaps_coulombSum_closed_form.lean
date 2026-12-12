-- Prove2me | solution 1 for FiniteFreeRootGaps.coulombSum_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:16:05.236889+00:00
-- url     : https://prove2.me/submissions/d24fe90c-2cc2-4bb6-a5d9-b1b332a292f7

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (n : Nat) :
    qEq (coulombSumQ n) ⟨n, n + 1⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold qEq at ih
    dsimp only [coulombSumQ, qAdd, qEq]
    let sn := (coulombSumQ k).num
    let sd := (coulombSumQ k).den
    change (sn * ((k + 1) * (k + 2)) + 1 * sd) * (k + 2) = (k + 1) * (sd * ((k + 1) * (k + 2)))
    have hih : sn * (k + 1) = k * sd := ih
    have h1 : sn * ((k + 1) * (k + 2)) = k * sd * (k + 2) := by
      have : sn * ((k + 1) * (k + 2)) = (sn * (k + 1)) * (k + 2) := by ac_rfl
      rw [this, hih]
    rw [h1, Nat.one_mul]
    have hfac : k * sd * (k + 2) + sd = sd * ((k + 1) * (k + 1)) := by
      have e1 : k * sd * (k + 2) = sd * (k * (k + 2)) := by ac_rfl
      have e2 : sd * (k * (k + 2)) + sd = sd * (k * (k + 2) + 1) := by
        rw [Nat.mul_add (sd) (k * (k + 2)) 1, Nat.mul_one]
      have e3 : k * (k + 2) + 1 = (k + 1) * (k + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [e1, e2, e3]
    rw [hfac]
    ac_rfl
