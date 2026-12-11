-- Prove2me | solution 1 for LogConcaveBarriers.kappa_half_power_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:40:23.945549+00:00
-- url     : https://prove2.me/submissions/ad539653-8791-4f3a-8dc2-bf68e12b511c

theorem solution (th : Int) :
    let u := 1 - th
    let w := th * u
    (u * u - th * th = 1 - 2 * th) ∧
    (u * u * u + th * th * th = 1 - 3 * w) ∧
    (u * u * u * u - th * th * th * th = (1 - 2 * th) * (1 - 2 * w)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have h1 : 2 * th * (2 * th) = 4 * (th * th) := by ac_rfl
    have h2 : 2 * th * (2 * (th * th)) = 4 * (th * th * th) := by ac_rfl
    rw [h1, h2]
    omega
