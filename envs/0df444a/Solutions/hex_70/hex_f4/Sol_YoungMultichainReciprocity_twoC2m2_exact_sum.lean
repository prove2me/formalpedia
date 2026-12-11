-- Prove2me | solution 1 for YoungMultichainReciprocity.twoC2m2_exact_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:48:40.466302+00:00
-- url     : https://prove2.me/submissions/448520de-14b3-43f0-9616-509acc111e5c

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (n q : Nat) (hq : 2 * q ≤ n) :
    twoC2m2 n q + q * (q + 1) * (q + 2) = (n + 1) * q * (q + 3) := by
  induction q with
  | zero => simp [twoC2m2]
  | succ r ih =>
    have hih := ih (by omega)
    unfold twoC2m2 twoCountInterval
    have hterm : 2 * (n - (r + 1)) + 2 - (r + 1) + 3 * (r + 1) = 2 * n + 2 := by omega
    have hstep1 : (r + 1 + 1) * (2 * (n - (r + 1)) + 2 - (r + 1)) + 3 * (r + 1) * (r + 2)
        = (2 * n + 2) * (r + 2) := by
      have hr2 : r + 1 + 1 = r + 2 := rfl
      rw [hr2]
      calc
        (r + 2) * (2 * (n - (r + 1)) + 2 - (r + 1)) + 3 * (r + 1) * (r + 2)
          = (r + 2) * (2 * (n - (r + 1)) + 2 - (r + 1)) + (r + 2) * (3 * (r + 1)) := by
              rw [Nat.mul_comm (3 * (r + 1)) (r + 2)]
        _ = (r + 2) * ((2 * (n - (r + 1)) + 2 - (r + 1)) + 3 * (r + 1)) := (Nat.mul_add _ _ _).symm
        _ = (r + 2) * (2 * n + 2) := by rw [hterm]
        _ = (2 * n + 2) * (r + 2) := Nat.mul_comm _ _
    have hstep2 : (r + 1) * (r + 1 + 1) * (r + 1 + 2) = r * (r + 1) * (r + 2) + 3 * (r + 1) * (r + 2) := by
      have hr2 : r + 1 + 1 = r + 2 := rfl
      have hr3 : r + 1 + 2 = r + 3 := rfl
      rw [hr2, hr3]
      have hcomm : (r + 1) * (r + 2) * (r + 3) = (r + 3) * ((r + 1) * (r + 2)) := Nat.mul_comm _ _
      rw [hcomm, Nat.add_mul, ← Nat.mul_assoc r (r + 1) (r + 2), ← Nat.mul_assoc 3 (r + 1) (r + 2)]
    have hstep3 : (n + 1) * (r + 1) * (r + 1 + 3) = (n + 1) * r * (r + 3) + (2 * n + 2) * (r + 2) := by
      have hr4 : r + 1 + 3 = r + 4 := rfl
      rw [hr4]
      have h2n2 : 2 * n + 2 = (n + 1) * 2 := by omega
      rw [h2n2, Nat.mul_assoc (n + 1) (r + 1) (r + 4), Nat.mul_assoc (n + 1) r (r + 3),
          Nat.mul_assoc (n + 1) 2 (r + 2), ← Nat.mul_add]
      congr 1
      have hL : (r + 1) * (r + 4) = r * r + 5 * r + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hR : r * (r + 3) + 2 * (r + 2) = r * r + 5 * r + 4 := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      omega
    rw [hstep2, hstep3]
    omega
