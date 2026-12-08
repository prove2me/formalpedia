-- Prove2me | solution 1 for LineGraphCore.rook_sym_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:47:22.481655+00:00
-- url     : https://prove2.me/submissions/a65871f8-48cb-44f9-b377-544c0fe0add4

theorem solution (m : Nat) (hm : 3 ≤ m) :
    (2 * m - 2) + (m - 2) * (m - 2) + (2 * m - 3) + 1 = m * m := by
  rcases m with _ | _ | k
  · omega
  · omega
  · have hk : k + 1 + 1 - 2 = k := by omega
    have hsq : (k + 1 + 1) * (k + 1 + 1) = k * k + 4 * k + 4 := by
      have h2 : k + 1 + 1 = k + 2 := rfl
      rw [h2, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    rw [hk, hsq]
    omega
