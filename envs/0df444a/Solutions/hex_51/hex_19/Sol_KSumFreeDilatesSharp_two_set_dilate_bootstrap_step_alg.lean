-- Prove2me | solution 1 for KSumFreeDilatesSharp.two_set_dilate_bootstrap_step_alg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:18:29.598692+00:00
-- url     : https://prove2.me/submissions/46d413e3-afe7-4a10-adb2-e8fdff145a86

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution
    (k u nX nY nXj nYj Cu Cu1 : Int)
    (hk : 2 ≤ k)
    (hu_lo : 2 * (k + 1) ≤ u)
    (hu_hi : u + 1 ≤ k * (k + 1))
    (hX : 1 ≤ nX)
    (_hCu_nn : 1 ≤ Cu)
    (hCu1_2 : 2 * Cu ≤ Cu1)
    (hCu1_kk : k * (k - 1) ≤ Cu1) :
    -- Case 1 (FD mod k): k*|X| + |Y| - k >= ((u+1)/(k+1))*|X| + |Y| - C_{u+1}
    ((k + 1) * (k * nX + nY - k) ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 2 (X_j = empty): (|X| + |Y_j| - 1) + (u/(k+1))*|X| + (|Y| - |Y_j|) - C_u
    ((k + 1) * (nX + nYj - 1) + (u * nX + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 3 (small class (k+1)*|X_j| <= |X|):
    ((k + 1) * nXj ≤ nX →
      (k + 1) * (nX + nYj - 1) + (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 4a (non-FD Y'_j with (k+1)*|X_w| >= |X|):
    ((u * nXj + (k + 1) * nYj - (k + 1) * Cu) + nX +
      (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 4b (all m <= k-1 classes Y'_j are FD mod k):
    ((k + 1) * (k * nX + nY - k * (k - 1))
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) := by
  have hk1_pos : 0 < k + 1 := by omega
  have hCu1_ge_k : k ≤ Cu1 := by
    have h1 : k ≤ k * (k - 1) := by
      have : 0 ≤ k * (k - 2) := Int.mul_nonneg (by omega) (by omega)
      have eq1 : k * (k - 1) - k = k * (k - 2) := by
        rw [Int.mul_sub, Int.mul_sub]
        omega
      omega
    omega
  have h_gap : (k + 1) * k - (u + 1) ≥ 0 := by
    have : (k + 1) * k = k * (k + 1) := Int.mul_comm (k + 1) k
    omega
  have h_prod_ge : ((k + 1) * k - (u + 1)) * nX ≥ 0 :=
    Int.mul_nonneg h_gap (by omega)
  have hk1_nX : (k + 1) * nX = k * nX + nX := by rw [Int.add_mul, Int.one_mul]
  have hu1_nX : (u + 1) * nX = u * nX + nX := by rw [Int.add_mul, Int.one_mul]
  -- Case 1
  have hc1 : (k + 1) * (k * nX + nY - k) ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1 := by
    have hdiff : (k + 1) * (k * nX + nY - k) - ((u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1)
        = ((k + 1) * k - (u + 1)) * nX + (k + 1) * (Cu1 - k) := by
      rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have ha : (k + 1) * (k * nX) = (k + 1) * k * nX := (Int.mul_assoc (k + 1) k nX).symm
      omega
    have h2 : (k + 1) * (Cu1 - k) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  -- Case 2
  have hc2 : (k + 1) * (nX + nYj - 1) + (u * nX + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1 := by
    have hdiff : (k + 1) * (nX + nYj - 1) + (u * nX + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        - ((u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1)
        = k * nX + (k + 1) * (Cu1 - Cu - 1) := by
      have e1 : (k + 1) * (nX + nYj - 1) = (k + 1) * nX + (k + 1) * nYj - (k + 1) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have e2 : (k + 1) * (nY - nYj) = (k + 1) * nY - (k + 1) * nYj := Int.mul_sub _ _ _
      have e3 : (k + 1) * (Cu1 - Cu - 1) = (k + 1) * Cu1 - (k + 1) * Cu - (k + 1) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
      omega
    have hkn : 0 ≤ k * nX := Int.mul_nonneg (by omega) (by omega)
    have hcc : 0 ≤ (k + 1) * (Cu1 - Cu - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  -- Case 3
  have hc3 : (k + 1) * nXj ≤ nX →
      (k + 1) * (nX + nYj - 1) + (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1 := by
    intro hsmall
    have h_u_nn : 0 ≤ u := by omega
    have h_un : u * ((k + 1) * nXj) ≤ u * nX := Int.mul_le_mul_of_nonneg_left hsmall h_u_nn
    have h_kku : u ≤ k * (k + 1) := by omega
    have h_ux : u * nX ≤ (k * (k + 1)) * nX := Int.mul_le_mul_of_nonneg_right h_kku (by omega)
    have h_main : (k + 1) * (k * nX - u * nXj) ≥ 0 := by
      have eq1 : (k + 1) * (k * nX - u * nXj) = (k * (k + 1)) * nX - u * ((k + 1) * nXj) := by
        rw [Int.mul_sub]
        have e1 : (k + 1) * (k * nX) = (k * (k + 1)) * nX := by
          rw [← Int.mul_assoc, Int.mul_comm (k + 1) k]
        have e2 : (k + 1) * (u * nXj) = u * ((k + 1) * nXj) := by
          rw [← Int.mul_assoc, Int.mul_comm (k + 1) u, Int.mul_assoc]
        omega
      omega
    have h_knu : 0 ≤ k * nX - u * nXj := by
      if hneg : k * nX - u * nXj < 0 then
        have : (k + 1) * (k * nX - u * nXj) < 0 := by
          have : (k + 1) * (-(k * nX - u * nXj)) > 0 := Int.mul_pos hk1_pos (by omega)
          rw [Int.mul_neg] at this
          omega
        omega
      else
        omega
    have hdiff : (k + 1) * (nX + nYj - 1) + (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        - ((u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1)
        = (k * nX - u * nXj) + (k + 1) * (Cu1 - Cu - 1) := by
      have e1 : (k + 1) * (nX + nYj - 1) = (k + 1) * nX + (k + 1) * nYj - (k + 1) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have e2 : u * (nX - nXj) = u * nX - u * nXj := Int.mul_sub _ _ _
      have e3 : (k + 1) * (nY - nYj) = (k + 1) * nY - (k + 1) * nYj := Int.mul_sub _ _ _
      have e4 : (k + 1) * (Cu1 - Cu - 1) = (k + 1) * Cu1 - (k + 1) * Cu - (k + 1) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
      omega
    have hcc : 0 ≤ (k + 1) * (Cu1 - Cu - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  -- Case 4a
  have hc4a : (u * nXj + (k + 1) * nYj - (k + 1) * Cu) + nX +
      (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1 := by
    have hdiff : (u * nXj + (k + 1) * nYj - (k + 1) * Cu) + nX +
        (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        - ((u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1)
        = (k + 1) * (Cu1 - 2 * Cu) := by
      have e1 : u * (nX - nXj) = u * nX - u * nXj := Int.mul_sub _ _ _
      have e2 : (k + 1) * (nY - nYj) = (k + 1) * nY - (k + 1) * nYj := Int.mul_sub _ _ _
      have e3 : (k + 1) * (Cu1 - 2 * Cu) = (k + 1) * Cu1 - 2 * ((k + 1) * Cu) := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (k + 1) 2, Int.mul_assoc]
      omega
    have hcc : 0 ≤ (k + 1) * (Cu1 - 2 * Cu) := Int.mul_nonneg (by omega) (by omega)
    omega
  -- Case 4b
  have hc4b : (k + 1) * (k * nX + nY - k * (k - 1))
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1 := by
    have e1 : (k + 1) * (k * nX + nY - k * (k - 1))
        = (k + 1) * k * nX + (k + 1) * nY - (k + 1) * (k * (k - 1)) := by
      rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc]
    have e2 : ((k + 1) * k - (u + 1)) * nX = (k + 1) * k * nX - (u + 1) * nX :=
      Int.sub_mul _ _ _
    have e3 : (k + 1) * (Cu1 - k * (k - 1)) = (k + 1) * Cu1 - (k + 1) * (k * (k - 1)) :=
      Int.mul_sub _ _ _
    have h2 : 0 ≤ (k + 1) * (Cu1 - k * (k - 1)) := Int.mul_nonneg (by omega) (by omega)
    omega
  exact ⟨hc1, hc2, hc3, hc4a, hc4b⟩
