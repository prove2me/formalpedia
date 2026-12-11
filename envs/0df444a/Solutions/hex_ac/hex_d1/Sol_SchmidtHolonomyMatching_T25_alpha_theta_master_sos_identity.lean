-- Prove2me | solution 1 for SchmidtHolonomyMatching.T25_alpha_theta_master_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:38:11.913628+00:00
-- url     : https://prove2.me/submissions/7d0359b3-ae4e-4133-bf4d-064222fa4d5c

theorem solution (m t : Int) :
    let d := m + 1
    let u := 1 + m * t * t
    let v := 1 + m * t
    (d * d + d - 1) * (u * u)
      - (d * (v * v) * u + d * m * (1 + m * t * t * t * t))
    = m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) := by
  dsimp only
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have r1 : ∀ a : Int, t * (m * a) = m * (t * a) := fun a => Int.mul_left_comm t m a
  simp only [r1]
  omega
