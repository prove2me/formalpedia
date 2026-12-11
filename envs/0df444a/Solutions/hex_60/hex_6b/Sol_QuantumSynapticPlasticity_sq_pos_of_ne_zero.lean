-- Prove2me | solution 1 for QuantumSynapticPlasticity.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:46:43.852416+00:00
-- url     : https://prove2.me/submissions/f9d47e5c-c7ca-4dc3-aa0b-a9f1564d9f00

theorem solution (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      have h : Int.ofNat (k + 1) * Int.ofNat (k + 1) = ((k + 1) * (k + 1) : Nat) := rfl
      rw [h]
      exact Int.natCast_pos.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [h]
    exact Int.natCast_pos.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
