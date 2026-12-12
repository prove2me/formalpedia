-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.choi_lam_and_all_N_cyclic_laplacian_cone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:08:13.569271+00:00
-- url     : https://prove2.me/submissions/348da0e0-49ea-4d68-8b01-6e2c1e13085a

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int
import Theorems.hex_be.hex_32.Thm_ShapiroKaramataAczelVascGeometry_sum1_congr
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (a b c x y z : Int) (u : Nat → Int) (N : Nat) :
    2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c)
      = (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ∧
    (0 ≤ a + b + c → 3 * a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 ∧
    (let nxt : Nat → Nat := fun i => if i = N + 1 then 1 else i + 1;
     sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1)
       = 2 * sum1 (fun i => u i ^ 2) (N + 1) - 2 * sum1 (fun i => u i * u (nxt i)) (N + 1) ∧
     sum1 (fun i => u i * u (nxt i)) (N + 1) ≤ sum1 (fun i => u i ^ 2) (N + 1)) := by
  have hcub : ∀ p q r : Int,
      2 * (p ^ 3 + q ^ 3 + r ^ 3 - 3 * p * q * r)
        = (p + q + r) * ((p - q) ^ 2 + (q - r) ^ 2 + (r - p) ^ 2) := by
    intro p q r; grind
  have hcl : 3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 := by
    -- Exact cubic AM-GM on U = x^4*y^2, V = y^4*z^2, W = z^4*x^2:
    -- 2*((U+V+W)^3 - 27*U*V*W) = (U+V+W)*sum(U-V)^2 + 6*sum W*(U-V)^2 >= 0, and U*V*W = (x^2*y^2*z^2)^3!
    let U := x ^ 4 * y ^ 2
    let V := y ^ 4 * z ^ 2
    let W := z ^ 4 * x ^ 2
    let P := x ^ 2 * y ^ 2 * z ^ 2
    have hU : 0 ≤ U := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hV : 0 ≤ V := by
      have : y ^ 4 = (y ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hW : 0 ≤ W := by
      have : z ^ 4 = (z ^ 2) ^ 2 := by grind
      exact Int.mul_nonneg (by rw [this]; exact sq_nonneg_int _) (sq_nonneg_int _)
    have hP : 0 ≤ P := Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)) (sq_nonneg_int _)
    have hamgm : 2 * ((U + V + W) ^ 3 - 27 * U * V * W)
        = (U + V + W) * ((U - V) ^ 2 + (V - W) ^ 2 + (W - U) ^ 2)
          + 6 * (W * (U - V) ^ 2 + U * (V - W) ^ 2 + V * (W - U) ^ 2) := by grind
    have hprod : 27 * U * V * W = (3 * P) ^ 3 := by grind
    have hnn1 : 0 ≤ (U + V + W) * ((U - V) ^ 2 + (V - W) ^ 2 + (W - U) ^ 2) :=
      Int.mul_nonneg (by omega) (by have := sq_nonneg_int (U - V); have := sq_nonneg_int (V - W); have := sq_nonneg_int (W - U); omega)
    have hnn2 : 0 ≤ 6 * (W * (U - V) ^ 2 + U * (V - W) ^ 2 + V * (W - U) ^ 2) :=
      Int.mul_nonneg (by omega)
        (by have := Int.mul_nonneg hW (sq_nonneg_int (U - V))
            have := Int.mul_nonneg hU (sq_nonneg_int (V - W))
            have := Int.mul_nonneg hV (sq_nonneg_int (W - U)); omega)
    have hcube_le : (3 * P) ^ 3 ≤ (U + V + W) ^ 3 := by omega
    by_cases hle : 3 * P ≤ U + V + W
    · dsimp only [U, V, W, P] at hle
      have h3 : 3 * (x ^ 2 * y ^ 2 * z ^ 2) = 3 * x ^ 2 * y ^ 2 * z ^ 2 := by grind
      omega
    · have hdiff : 0 < 3 * P - (U + V + W) := by omega
      have hfac : (3 * P) ^ 3 - (U + V + W) ^ 3
          = (3 * P - (U + V + W)) * ((3 * P) ^ 2 + (3 * P) * (U + V + W) + (U + V + W) ^ 2) := by grind
      have hquad : 0 < (3 * P) ^ 2 + (3 * P) * (U + V + W) + (U + V + W) ^ 2 := by
        have hp3 : 0 < 3 * P := by omega
        have hsq : 0 < (3 * P) ^ 2 := by
          have heq : (3 * P) ^ 2 = (3 * P) * (3 * P) := by grind
          rw [heq]
          exact Int.mul_pos hp3 hp3
        have hm := Int.mul_nonneg (by omega : 0 ≤ 3 * P) (by omega : 0 ≤ U + V + W)
        have hsq2 := sq_nonneg_int (U + V + W)
        omega
      have hgt := Int.mul_pos hdiff hquad
      omega
  refine ⟨hcub a b c, ?_, hcl, ?_⟩
  · intro hsum
    have h := hcub a b c
    have hsq : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
      have := sq_nonneg_int (a - b); have := sq_nonneg_int (b - c); have := sq_nonneg_int (c - a); omega
    have hnn := Int.mul_nonneg hsum hsq
    omega
  · dsimp only
    let nxt : Nat → Nat := fun i => if i = N + 1 then 1 else i + 1
    have hexp : ∀ m : Nat,
        sum1 (fun i => (u i - u (nxt i)) ^ 2) m
          = sum1 (fun i => u i ^ 2) m + sum1 (fun i => u (nxt i) ^ 2) m - 2 * sum1 (fun i => u i * u (nxt i)) m := by
      intro m
      induction m with
      | zero => simp [sum1]
      | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
    -- Cyclic shift preserves sum of squares over 1..(N+1)
    have hshift : sum1 (fun i => u (nxt i) ^ 2) (N + 1) = sum1 (fun i => u i ^ 2) (N + 1) := by
      have hpref : ∀ k : Nat, k ≤ N →
          sum1 (fun i => u (nxt i) ^ 2) k = sum1 (fun i => u (i + 1) ^ 2) k := by
        intro k hk
        apply sum1_congr k
        intro i hi1 hik
        have hne : i ≠ N + 1 := by omega
        simp [nxt, hne]
      have hshift_raw : ∀ k : Nat,
          sum1 (fun i => u (i + 1) ^ 2) k + u 1 ^ 2 = sum1 (fun i => u i ^ 2) (k + 1) := by
        intro k
        induction k with
        | zero => simp [sum1]
        | succ r ihr => rw [sum1, sum1, ← ihr]; omega
      rw [sum1, hpref N (by omega)]
      have hlast : nxt (N + 1) = 1 := by simp [nxt]
      rw [hlast]
      exact hshift_raw N
    have hlap : sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1)
        = 2 * sum1 (fun i => u i ^ 2) (N + 1) - 2 * sum1 (fun i => u i * u (nxt i)) (N + 1) := by
      rw [hexp (N + 1), hshift]; omega
    have hnn : 0 ≤ sum1 (fun i => (u i - u (nxt i)) ^ 2) (N + 1) :=
      sum1_nonneg (N + 1) (fun k _ _ => sq_nonneg_int _)
    dsimp only [nxt] at hlap hnn
    exact ⟨hlap, by omega⟩
