-- Prove2me | solution 1 for KPathBorderedSporadicCore.thm2_even_k_kernel_shift_and_ramp_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:58:29.285586+00:00
-- url     : https://prove2.me/submissions/a7a974e8-ddb3-4333-809d-96f9e6137238

theorem solution (m q t : Nat) (hm : m ≥ 1) :
    let k : Nat := 2 * m
    -- (1) Exact inner product beta^T w_L = m and det(I_h + 2t w_L beta^T) = 1 + 2*t*m = t*k + 1
    (1 + 2 * t * m = t * k + 1) ∧
    -- (2) Strict all-q ramp gap: k/2 - k*q/(2*(q+1)) = k/(2*(q+1)) > 0, cleared by 2*(q+1):
    (k * (q + 1) - k * q = k ∧ k > 0) ∧
    -- (3) Strict upper bound q(qh) < (k-1)/2? Actually q(qh) <= (k-1)/2 for 1 <= q <= k-1:
    --     Cleared by 2*(q+1): k*q <= (k - 1)*(q + 1) <-> q + 1 <= k
    (q + 1 ≤ k → k * q ≤ (k - 1) * (q + 1)) ∧
    -- (4) Alternating sum of y_L^T 1_{P_k} over m pairs of blocks: m * 1 = m = k/2
    (2 * m = k) := by
  intro k
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [k]
    have : 2 * t * m = t * (2 * m) := by
      calc 2 * t * m = t * 2 * m := by rw [Nat.mul_comm 2 t]
        _ = t * (2 * m) := by rw [Nat.mul_assoc]
    omega
  · constructor
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    · dsimp [k]; omega
  · intro hqk
    have hk1 : k ≥ 1 := by dsimp [k]; omega
    have hmul : (k - 1) * (q + 1) = k * (q + 1) - (q + 1) := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [hmul, Nat.mul_add, Nat.mul_one]
    omega
  · rfl
