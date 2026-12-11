-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.general_b_blowup_taylor_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:06:34.840082+00:00
-- url     : https://prove2.me/submissions/5382cd63-06ae-4b04-bf85-777683976428

theorem solution (q b : Int) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    let N_b := b * n_q
    let K_b := N_b - r_q
    2 * (K_b * (N_b - 1) + r_q * (b * q * q + b - 1)) =
      N_b * (N_b - 1) + K_b * (K_b + 1) + (2 * b - 1) * q * (q - 1) * r_q := by
  dsimp only
  let r : Int := q * q - q + 1
  let N : Int := b * (q * q * q + 1)
  change 2 * ((N - r) * (N - 1) + r * (b * q * q + b - 1)) =
    N * (N - 1) + (N - r) * (N - r + 1) + (2 * b - 1) * q * (q - 1) * r
  have hcomb : 2 * ((N - r) * (N - 1)) - (N * (N - 1) + (N - r) * (N - r + 1)) =
      -(2 * (N - r) + r * (r - 1)) := by
    have a1 : (N - r) * (N - 1) = N * N - N - r * N + r := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
    have a2 : N * (N - 1) = N * N - N := by rw [Int.mul_sub, Int.mul_one]
    have a3 : (N - r) * (N - r + 1) = N * N - 2 * (r * N) + r * r + N - r := by
      rw [Int.mul_add, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcm : N * r = r * N := Int.mul_comm N r
      omega
    have a4 : r * (r - 1) = r * r - r := by rw [Int.mul_sub, Int.mul_one]
    omega
  have hN_r : N = b * (q + 1) * r := by
    have hfac : q * q * q + 1 = (q + 1) * r := by
      dsimp only [r]
      rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
      have hq3 : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
      omega
    dsimp only [N]
    rw [hfac, ← Int.mul_assoc]
  have h_inner : 2 * (b * q * q + b - 1) - 2 * (b * (q + 1)) + 2 - (r - 1) =
      (2 * b - 1) * q * (q - 1) := by
    dsimp only [r]
    have m1 : 2 * (b * q * q + b - 1) = 2 * (b * (q * q)) + 2 * b - 2 := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_assoc b q q]
    have m2 : 2 * (b * (q + 1)) = 2 * (b * q) + 2 * b := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
    have m3 : (2 * b - 1) * q * (q - 1) = 2 * (b * (q * q)) - 2 * (b * q) - q * q + q := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      have c1 : 2 * b * q * q = 2 * (b * (q * q)) := by
        rw [Int.mul_assoc 2 b q, Int.mul_assoc 2 (b * q) q, Int.mul_assoc b q q]
      have c2 : 2 * b * q = 2 * (b * q) := Int.mul_assoc 2 b q
      omega
    omega
  have h2rem : 2 * (r * (b * q * q + b - 1)) - (2 * (N - r) + r * (r - 1)) =
      (2 * b - 1) * q * (q - 1) * r := by
    rw [hN_r]
    have hfac : 2 * (r * (b * q * q + b - 1)) - (2 * (b * (q + 1) * r - r) + r * (r - 1)) =
        r * (2 * (b * q * q + b - 1) - 2 * (b * (q + 1)) + 2 - (r - 1)) := by
      have a1 : r * (2 * (b * q * q + b - 1)) = 2 * (r * (b * q * q + b - 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
      have a2 : r * (2 * (b * (q + 1))) = 2 * (b * (q + 1) * r) := by
        calc r * (2 * (b * (q + 1))) = 2 * (r * (b * (q + 1))) := by
              rw [← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
          _ = 2 * (b * (q + 1) * r) := by rw [Int.mul_comm r (b * (q + 1))]
      have a3 : r * 2 = 2 * r := Int.mul_comm r 2
      have hdist : r * (2 * (b * q * q + b - 1) - 2 * (b * (q + 1)) + 2 - (r - 1)) =
          r * (2 * (b * q * q + b - 1)) - r * (2 * (b * (q + 1))) + r * 2 - r * (r - 1) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
      rw [hdist, a1, a2, a3]
      omega
    rw [hfac, h_inner, Int.mul_comm]
  rw [Int.mul_add]
  omega
