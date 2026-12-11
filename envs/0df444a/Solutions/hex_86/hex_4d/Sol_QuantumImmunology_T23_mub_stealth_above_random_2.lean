-- Prove2me | solution 2 for QuantumImmunology.T23_mub_stealth_above_random
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:57:25.908728+00:00
-- url     : https://prove2.me/submissions/629a1ac0-92c3-437b-941b-fd3c77f7911c

theorem solution (alpha g d : Int)
    (ha : 0 < alpha) (hd : 2 ≤ d) :
    let Qd := alpha - d * (alpha - g) - d * g
    Qd = -(alpha * (d - 1)) ∧ Qd < 0 := by
  dsimp only
  have hid : alpha - d * (alpha - g) - d * g = -(alpha * (d - 1)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_comm d alpha]; omega
  refine ⟨hid, ?_⟩
  have hpos : 0 < alpha * (d - 1) := Int.mul_pos ha (by omega)
  omega
