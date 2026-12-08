-- Prove2me | solution 1 for RGraphMycielskianSNFCore.coprime_ak_plus_one_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:45:03.691196+00:00
-- url     : https://prove2.me/submissions/119fe115-7ec3-44af-9ee9-e387dbb84600

theorem solution (a k : Nat) :
    Nat.gcd (a * k + 1) k = 1 := by
  have h1 : (a * k + 1) % k = 1 % k := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  cases k with
  | zero => simp
  | succ k' =>
    cases k' with
    | zero => simp
    | succ k'' =>
      have hk : 1 < k'' + 2 := by omega
      have hmod : (a * (k'' + 2) + 1) % (k'' + 2) = 1 := by
        rw [h1, Nat.mod_eq_of_lt hk]
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_one_left]
