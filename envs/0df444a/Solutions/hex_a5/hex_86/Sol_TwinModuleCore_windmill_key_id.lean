-- Prove2me | solution 1 for TwinModuleCore.windmill_key_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:21:09.701589+00:00
-- url     : https://prove2.me/submissions/a3962320-acf7-46af-a279-de64aa19f396

theorem solution (c r m : Nat) (hr : 1 ≤ r) :
    (c + r * m) + c * (r - 1) = r * (c + m) := by
  have hcr : c + c * (r - 1) = r * c := by
    have h1 : 1 + (r - 1) = r := by omega
    calc
      c + c * (r - 1) = c * 1 + c * (r - 1) := by rw [Nat.mul_one]
      _ = c * (1 + (r - 1)) := (Nat.mul_add c 1 (r - 1)).symm
      _ = c * r := by rw [h1]
      _ = r * c := Nat.mul_comm c r
  calc
    (c + r * m) + c * (r - 1) = (c + c * (r - 1)) + r * m := by omega
    _ = r * c + r * m := by rw [hcr]
    _ = r * (c + m) := (Nat.mul_add r c m).symm
