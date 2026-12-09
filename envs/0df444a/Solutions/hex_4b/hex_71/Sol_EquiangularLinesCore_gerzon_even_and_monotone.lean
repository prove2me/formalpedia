-- Prove2me | solution 1 for EquiangularLinesCore.gerzon_even_and_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:32:07.202586+00:00
-- url     : https://prove2.me/submissions/5cb7aab8-79bb-4def-803d-36fca7f00dae

theorem solution (d d1 d2 : Nat) (hle : d1 ≤ d2) :
    (d * (d + 1)) % 2 = 0 ∧ d1 * (d1 + 1) ≤ d2 * (d2 + 1) := by
  constructor
  · induction d with
    | zero => rfl
    | succ k ih =>
      have hexp : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
          _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      rw [hexp]; omega
  · exact Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
