-- Prove2me | solution 1 for QuantumEpigenetics.T03_bloch_isotropic_autocatalysis
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:59:27.704066+00:00
-- url     : https://prove2.me/submissions/e8ffe00d-ec53-4125-a843-3d36a2279267

theorem solution (x y z : Int) :
    let r2 := x * x + y * y + z * z
    let tr4 := 1 + r2
    (tr4 - tr4 = 0) ∧ (2 * x - tr4 * x = (1 - r2) * x) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  rw [Int.sub_mul, Int.add_mul, Int.one_mul]
  omega
