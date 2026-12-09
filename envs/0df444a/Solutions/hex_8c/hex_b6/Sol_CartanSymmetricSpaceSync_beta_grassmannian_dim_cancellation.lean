-- Prove2me | solution 1 for CartanSymmetricSpaceSync.beta_grassmannian_dim_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:38:41.141077+00:00
-- url     : https://prove2.me/submissions/ef295c56-007c-42c3-96be-1bed15642189

theorem solution (beta r d t1 : Int) :
    2 * beta * (r * r - d * t1) +
    2 * beta * ((r - t1) * (r - t1) + t1 * (d - 2 * r + t1)) =
    4 * beta * ((r - t1) * (r - t1)) := by
  have h1 : (r - t1) * (r - t1) = r * r - 2 * (r * t1) + t1 * t1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hrt : t1 * r = r * t1 := Int.mul_comm t1 r
    omega
  have h2 : t1 * (d - 2 * r + t1) = d * t1 - 2 * (r * t1) + t1 * t1 := by
    rw [Int.mul_add, Int.mul_sub]
    have htd : t1 * d = d * t1 := Int.mul_comm t1 d
    have htr : t1 * (2 * r) = 2 * (r * t1) := by
      rw [Int.mul_comm t1 (2 * r), Int.mul_assoc]
    omega
  have h3 : (r * r - d * t1) + ((r - t1) * (r - t1) + t1 * (d - 2 * r + t1)) =
            2 * ((r - t1) * (r - t1)) := by
    rw [h1, h2]
    omega
  calc
    2 * beta * (r * r - d * t1) + 2 * beta * ((r - t1) * (r - t1) + t1 * (d - 2 * r + t1))
      = 2 * beta * ((r * r - d * t1) + ((r - t1) * (r - t1) + t1 * (d - 2 * r + t1))) := by
          rw [← Int.mul_add]
    _ = 2 * beta * (2 * ((r - t1) * (r - t1))) := by rw [h3]
    _ = (2 * beta * 2) * ((r - t1) * (r - t1)) := by
          rw [← Int.mul_assoc (2 * beta) 2 ((r - t1) * (r - t1))]
    _ = (4 * beta) * ((r - t1) * (r - t1)) := by
          have hb : 2 * beta * 2 = 4 * beta := by omega
          rw [hb]
