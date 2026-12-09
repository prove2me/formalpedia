-- Prove2me | solution 1 for KPathBorderedSporadicCore.thm3_sporadic_nullity_divisor_and_twin_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:58:41.144887+00:00
-- url     : https://prove2.me/submissions/7e60cb85-c25d-46f7-bba4-cc96bb2dc972

theorem solution (a d : Nat) (hd : d ≥ 3) (hodd : d % 2 = 1) :
    -- (1) Odd-k divisor family: h = 2*a*d, k = h + 1; r1 = (d-1)*h < L_k = 2*k*h when a >= 1
    (a ≥ 1 → (d - 1) * (2 * a * d) < 2 * (2 * a * d + 1) * (2 * a * d)) ∧
    -- (2) Constant 2x2 determinant in Matrix Determinant Lemma for Branch 1b:
    --     det([[0, -1], [-1, -1]]) = 0*(-1) - (-1)*(-1) = -1
    ((0 : Int) * (-1) - (-1) * (-1) = -1) ∧
    -- (3) Even-k positive-determinant divisor family: k = 2*a*d, P_k = k*(k-1);
    --     (d-1)*k < P_k whenever a >= 1 (since d <= k - 1)
    (a ≥ 1 → (d - 1) * (2 * a * d) < (2 * a * d) * (2 * a * d - 1)) ∧
    -- (4) Even-k (k+4)-divisor family boundary condition:
    --     If k = 2*d - 4 (the 2d = k+4 boundary), then d' = d - 2 satisfies k = 2*d'
    --     and (d - 1)*(k - 4) + 2 = (d' - 1)*k - 2 (collision with singular locus!)
    (d ≥ 5 → (d - 1) * ((2 * d - 4) - 4) + 2 = ((d - 2) - 1) * (2 * d - 4) - 2) ∧
    -- (5) Exact parity: (d - 1) is even for every odd d >= 3
    ((d - 1) % 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    have hh : 2 * a * d > 0 := by
      have : 2 * a ≥ 2 := by omega
      have : 2 * a * d ≥ 2 * 3 := Nat.mul_le_mul ‹2 * a ≥ 2› hd
      omega
    have hlt : d - 1 < 2 * (2 * a * d + 1) := by
      have : 2 * a * d ≥ 2 * d := by
        have : 2 * a ≥ 2 := by omega
        exact Nat.mul_le_mul_right d this
      omega
    exact Nat.mul_lt_mul_of_pos_right hlt hh
  · decide
  · intro ha
    have hk_pos : 2 * a * d > 0 := by
      have : 2 * a ≥ 2 := by omega
      have : 2 * a * d ≥ 2 * 3 := Nat.mul_le_mul this hd
      omega
    have hlt : d - 1 < 2 * a * d - 1 := by
      have : 2 * a * d ≥ 2 * d := by
        have : 2 * a ≥ 2 := by omega
        exact Nat.mul_le_mul_right d this
      omega
    calc (d - 1) * (2 * a * d)
        = (2 * a * d) * (d - 1) := by rw [Nat.mul_comm]
      _ < (2 * a * d) * (2 * a * d - 1) := Nat.mul_lt_mul_of_pos_left hlt hk_pos
  · intro hd5
    have h1 : (2 * d - 4) - 4 = 2 * d - 8 := by omega
    have h2 : (d - 2) - 1 = d - 3 := by omega
    rw [h1, h2]
    -- Compare (d - 1)*(2*d - 8) + 2 with (d - 3)*(2*d - 4) - 2
    -- LHS = 2d^2 - 10d + 10; RHS = (2d^2 - 10d + 12) - 2 = 2d^2 - 10d + 10
    have hl : (d - 1) * (2 * d - 8) + 2 = 2 * (d - 4) * (d - 1) + 2 := by
      have : 2 * d - 8 = 2 * (d - 4) := by omega
      rw [this, Nat.mul_comm (d - 1)]
    have hr : (d - 3) * (2 * d - 4) = 2 * (d - 2) * (d - 3) := by
      have : 2 * d - 4 = 2 * (d - 2) := by omega
      rw [this, Nat.mul_comm (d - 3)]
    rw [hl, hr]
    -- Show 2*(d-4)*(d-1) + 4 = 2*(d-2)*(d-3), i.e. (d-4)*(d-1) + 2 = (d-2)*(d-3)
    have hcore : (d - 4) * (d - 1) + 2 = (d - 2) * (d - 3) := by
      have hd_eq : d - 1 = (d - 3) + 2 := by omega
      have hd_eq2 : d - 2 = (d - 4) + 2 := by omega
      rw [hd_eq, hd_eq2, Nat.mul_add, Nat.add_mul]
      omega
    have h2core : 2 * ((d - 4) * (d - 1) + 2) = 2 * ((d - 2) * (d - 3)) := congrArg (2 * ·) hcore
    rw [Nat.mul_add] at h2core
    have ha1 : 2 * (d - 4) * (d - 1) = 2 * ((d - 4) * (d - 1)) := by rw [Nat.mul_assoc]
    have ha2 : 2 * (d - 2) * (d - 3) = 2 * ((d - 2) * (d - 3)) := by rw [Nat.mul_assoc]
    rw [ha1, ha2]
    omega
  · omega
