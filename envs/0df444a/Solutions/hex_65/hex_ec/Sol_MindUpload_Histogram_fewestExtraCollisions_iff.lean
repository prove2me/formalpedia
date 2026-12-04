-- Prove2me | solution 1 for MindUpload.Histogram.fewestExtraCollisions_iff
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:24:23.763128+00:00
-- url     : https://prove2.me/submissions/4c638a98-3171-4e59-b9c7-0de9f4160988

import Mathlib

open scoped BigOperators

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (a x : I → ℤ) (hx : ∀ i, 0 ≤ x i) (j₀ : I)
    (hmin : ∀ j, a j₀ + x j₀ ≤ a j + x j) :
    (∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∑ i, y i) = (∑ i, x i) →
       (∑ i, (a i + x i) * (a i + x i - 1)) ≤
       (∑ i, (a i + y i) * (a i + y i - 1))) ↔
    (∀ i, 0 < x i → a i + x i ≤ a j₀ + x j₀ + 1) := by
  let m : ℤ := a j₀ + x j₀
  have hm : ∀ i, m ≤ a i + x i := fun i => hmin i
  -- Key identity: for any feasible y with the same total mass, the change in the
  -- objective is 2 * sum_i d_i (b_i - m) + sum_i d_i^2, with b_i = a_i + x_i, d_i = y_i - x_i.
  have key : ∀ y : I → ℤ, (∑ i, y i) = (∑ i, x i) →
      (∑ i, (a i + y i) * (a i + y i - 1)) - (∑ i, (a i + x i) * (a i + x i - 1))
      = 2 * (∑ i, (y i - x i) * ((a i + x i) - m)) + ∑ i, (y i - x i) ^ 2 := by
    intro y hsum
    have hd : ∑ i, (y i - x i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      ring
    have hpt : ∀ i, (a i + y i) * (a i + y i - 1) - (a i + x i) * (a i + x i - 1)
        = 2 * ((y i - x i) * ((a i + x i) - m)) + (y i - x i) ^ 2
          + (2 * m - 1) * (y i - x i) := by
      intro i
      ring
    calc
      (∑ i, (a i + y i) * (a i + y i - 1)) - (∑ i, (a i + x i) * (a i + x i - 1))
          = ∑ i, ((a i + y i) * (a i + y i - 1) - (a i + x i) * (a i + x i - 1)) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ i, (2 * ((y i - x i) * ((a i + x i) - m)) + (y i - x i) ^ 2
              + (2 * m - 1) * (y i - x i)) := by
              exact Finset.sum_congr rfl (fun i _ => hpt i)
      _ = 2 * (∑ i, (y i - x i) * ((a i + x i) - m)) + ∑ i, (y i - x i) ^ 2 := by
              have h1 : (∑ i, 2 * ((y i - x i) * ((a i + x i) - m)))
                  = 2 * (∑ i, (y i - x i) * ((a i + x i) - m)) := by
                rw [Finset.mul_sum]
              have h3 : (∑ i, (2 * m - 1) * (y i - x i)) = 0 := by
                rw [← Finset.mul_sum, hd]
                ring
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h3]
              ring
  constructor
  · -- (⇒) Move one unit from a positive coordinate i to the minimum coordinate j₀.
    intro hQ i hxi
    by_cases hij : i = j₀
    · rw [hij]
      omega
    · let y : I → ℤ := fun k => if k = i then x i - 1 else if k = j₀ then x j₀ + 1 else x k
      have hdy : ∀ k, y k - x k
          = (if k = i then (-1 : ℤ) else 0) + (if k = j₀ then (1 : ℤ) else 0) := by
        intro k
        dsimp [y]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j₀
          · subst hkj; simp [hki, hij, Ne.symm hij]
          · simp [hki, hkj]
      have hy0 : ∀ k, 0 ≤ y k := by
        intro k
        have hxk := hx k
        have hxj := hx j₀
        dsimp [y]
        split_ifs with hki hkj
        · omega
        · omega
        · omega
      have hysum : ∑ k, y k = ∑ k, x k := by
        have hzero : (∑ k, (y k - x k)) = 0 := by
          simp only [hdy]
          simp [Finset.sum_add_distrib]
        have hsub : (∑ k, y k) - (∑ k, x k) = ∑ k, (y k - x k) := by
          rw [Finset.sum_sub_distrib]
        linarith
      have hQy := hQ y hy0 hysum
      have hkey := key y hysum
      have hsum1 : (∑ k, (y k - x k) * ((a k + x k) - m)) = - ((a i + x i) - m) := by
        calc
          (∑ k, (y k - x k) * ((a k + x k) - m))
              = ∑ k, (((if k = i then (-1 : ℤ) else 0) + (if k = j₀ then (1 : ℤ) else 0))
                  * ((a k + x k) - m)) := by
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [hdy k]
          _ = - ((a i + x i) - m) + ((a j₀ + x j₀) - m) := by
                  simp [Finset.sum_add_distrib, add_mul]
          _ = - ((a i + x i) - m) := by
                  have hzero : (a j₀ + x j₀) - m = 0 := by simp [m]
                  rw [hzero]; ring
      have hsum2 : (∑ k, (y k - x k) ^ 2) = 2 := by
        calc
          (∑ k, (y k - x k) ^ 2)
              = ∑ k, (((if k = i then (-1 : ℤ) else 0) + (if k = j₀ then (1 : ℤ) else 0)) ^ 2) := by
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [hdy k]
          _ = 2 := by
                  simp [Finset.sum_add_distrib, add_sq, mul_comm, hij, Ne.symm hij]
      have hdiff : (∑ k, (a k + y k) * (a k + y k - 1))
          - (∑ k, (a k + x k) * (a k + x k - 1)) = 2 * (m - (a i + x i)) + 2 := by
        rw [hkey, hsum1, hsum2]
        ring
      have h : 0 ≤ 2 * (m - (a i + x i)) + 2 := by linarith
      have hm2 : m = a j₀ + x j₀ := rfl
      rw [hm2] at h
      omega
  · -- (⇐) Pointwise bound 2 d_i (b_i - m) + d_i^2 ≥ d_i, then sum.
    intro hb y hy0 hsum
    have hkey := key y hsum
    have hdsum : (∑ k, (y k - x k)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      ring
    have hterm : ∀ k, y k - x k ≤ 2 * ((y k - x k) * ((a k + x k) - m)) + (y k - x k) ^ 2 := by
      intro k
      by_cases hd : y k - x k < 0
      · have hyk := hy0 k
        have hxk : 0 < x k := by omega
        have hbk : a k + x k ≤ m + 1 := by
          have h := hb k hxk
          have hm2 : m = a j₀ + x j₀ := rfl
          rw [hm2]
          exact h
        have he1 : (a k + x k) - m ≤ 1 := by linarith
        have hdle : y k - x k ≤ -1 := by omega
        have h1 : y k - x k ≤ (y k - x k) * ((a k + x k) - m) := by
          nlinarith [mul_le_mul_of_nonpos_left he1 (by omega : y k - x k ≤ 0)]
        have h2 : -(y k - x k) ≤ (y k - x k) ^ 2 := by
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -(y k - x k))
            (by omega : (0 : ℤ) ≤ -(y k - x k) - 1)]
        nlinarith [h1, h2]
      · have hd0 : 0 ≤ y k - x k := by omega
        have he0 : 0 ≤ (a k + x k) - m := by linarith [hm k]
        have h2 : y k - x k ≤ (y k - x k) ^ 2 := by
          by_cases hz : y k - x k = 0
          · simp [hz]
          · have h1 : 1 ≤ y k - x k := by omega
            nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ y k - x k - 1) hd0]
        have h3 : 0 ≤ 2 * ((y k - x k) * ((a k + x k) - m)) := by
          have h4 := mul_nonneg hd0 he0
          linarith
        linarith
    have hnonneg : 0 ≤ 2 * (∑ k, (y k - x k) * ((a k + x k) - m))
        + ∑ k, (y k - x k) ^ 2 := by
      have h1 : 0 ≤ ∑ k, (2 * ((y k - x k) * ((a k + x k) - m)) + (y k - x k) ^ 2
          - (y k - x k)) :=
        Finset.sum_nonneg (fun k _ => by linarith [hterm k])
      have hsplit : (∑ k, (2 * ((y k - x k) * ((a k + x k) - m)) + (y k - x k) ^ 2
            - (y k - x k)))
          = 2 * (∑ k, (y k - x k) * ((a k + x k) - m)) + ∑ k, (y k - x k) ^ 2
            - ∑ k, (y k - x k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit, hdsum] at h1
      linarith
    have hdiff : 0 ≤ (∑ k, (a k + y k) * (a k + y k - 1))
        - (∑ k, (a k + x k) * (a k + x k - 1)) := by
      rw [hkey]
      exact hnonneg
    linarith
