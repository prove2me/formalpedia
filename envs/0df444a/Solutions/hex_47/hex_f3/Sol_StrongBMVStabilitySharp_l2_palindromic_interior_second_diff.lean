-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_palindromic_interior_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:48:46.624271+00:00
-- url     : https://prove2.me/submissions/377f4bdc-e548-49cc-9099-c5a3d5201f57

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) :
    dNum m k - 2 * dNum m (k - 1) + dNum m (k - 2)
      = 20 * (k + 1) * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6) := by
  unfold dNum
  have h1 : (k - 1 + 1) * (k - 1 + 2) * (k - 1 + 3) = (k + 1) * (k * (k + 2)) := by
    have e1 : k - 1 + 1 = k := by omega
    have e2 : k - 1 + 2 = k + 1 := by omega
    have e3 : k - 1 + 3 = k + 2 := by omega
    rw [e1, e2, e3, Int.mul_comm k (k + 1), Int.mul_assoc]
  have h2 : (k - 2 + 1) * (k - 2 + 2) * (k - 2 + 3) = (k + 1) * ((k - 1) * k) := by
    have e1 : k - 2 + 1 = k - 1 := by omega
    have e2 : k - 2 + 2 = k := by omega
    have e3 : k - 2 + 3 = k + 1 := by omega
    rw [e1, e2, e3, Int.mul_comm ((k - 1) * k) (k + 1)]
  have h0 : (k + 1) * (k + 2) * (k + 3) = (k + 1) * ((k + 2) * (k + 3)) := Int.mul_assoc _ _ _
  rw [h0, h1, h2]
  suffices hcore :
      ((k + 2) * (k + 3)) * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)
      - 2 * (k * (k + 2)) * ((k - 1) * (k - 1) - 5 * (k - 1) * m + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20)
      + ((k - 1) * k) * ((k - 2) * (k - 2) - 5 * (k - 2) * m + 9 * (k - 2) + 10 * (m * m) - 10 * m + 20)
      = 20 * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6) by
    have fac :
        (k + 1) * ((k + 2) * (k + 3)) * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)
        - 2 * ((k + 1) * (k * (k + 2)) * ((k - 1) * (k - 1) - 5 * (k - 1) * m + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20))
        + (k + 1) * ((k - 1) * k) * ((k - 2) * (k - 2) - 5 * (k - 2) * m + 9 * (k - 2) + 10 * (m * m) - 10 * m + 20)
        = (k + 1) * (
            ((k + 2) * (k + 3)) * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)
            - 2 * (k * (k + 2)) * ((k - 1) * (k - 1) - 5 * (k - 1) * m + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20)
            + ((k - 1) * k) * ((k - 2) * (k - 2) - 5 * (k - 2) * m + 9 * (k - 2) + 10 * (m * m) - 10 * m + 20)) := by
      generalize (k + 2) * (k + 3) = P0
      generalize k * (k + 2) = P1
      generalize (k - 1) * k = P2
      generalize k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20 = Q0
      generalize (k - 1) * (k - 1) - 5 * (k - 1) * m + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20 = Q1
      generalize (k - 2) * (k - 2) - 5 * (k - 2) * m + 9 * (k - 2) + 10 * (m * m) - 10 * m + 20 = Q2
      have t0 : (k + 1) * P0 * Q0 = (k + 1) * (P0 * Q0) := Int.mul_assoc _ _ _
      have t1 : 2 * ((k + 1) * P1 * Q1) = (k + 1) * (2 * P1 * Q1) := by
        calc 2 * ((k + 1) * P1 * Q1) = 2 * ((k + 1) * (P1 * Q1)) := by rw [Int.mul_assoc]
        _ = (k + 1) * (2 * (P1 * Q1)) := Int.mul_left_comm 2 (k + 1) (P1 * Q1)
        _ = (k + 1) * (2 * P1 * Q1) := by rw [← Int.mul_assoc 2 P1 Q1]
      have t2 : (k + 1) * P2 * Q2 = (k + 1) * (P2 * Q2) := Int.mul_assoc _ _ _
      rw [t0, t1, t2, ← Int.mul_sub, ← Int.mul_add]
    rw [fac, hcore, Int.mul_left_comm (k + 1) 20, ← Int.mul_assoc]
  have p0 : (k + 2) * (k + 3) = k * k + 5 * k + 6 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have p1 : k * (k + 2) = k * k + 2 * k := by rw [Int.mul_add, Int.mul_comm k 2]
  have p2 : (k - 1) * k = k * k - k := by rw [Int.sub_mul, Int.one_mul]
  have q1 : (k - 1) * (k - 1) = k * k - 2 * k + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have q2 : (k - 2) * (k - 2) = k * k - 4 * k + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have km1 : 5 * (k - 1) * m = 5 * (k * m) - 5 * m := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
  have km2 : 5 * (k - 2) * m = 5 * (k * m) - 10 * m := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have c : 5 * 2 * m = 10 * m := rfl
    rw [c]
  have km0 : 5 * k * m = 5 * (k * m) := Int.mul_assoc 5 k m
  have rkm : 3 * k * m = 3 * (k * m) := Int.mul_assoc 3 k m
  have hM : 20 * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6)
      = 20 * (k * k) - 60 * (k * m) + 100 * k + 6 * (10 * (m * m) - 10 * m + 20) := by
    rw [rkm]; omega
  rw [hM, p0, p1, p2, q1, q2, km1, km2, km0]
  have f0 : (k * k + 5 * k + 6) * (k * k - 5 * (k * m) + 9 * k + 10 * (m * m) - 10 * m + 20)
      = (1 * (k * k) + 5 * k + 6) * (1 * (k * k) + (9 - 5 * m) * k + (10 * (m * m) - 10 * m + 20)) := by
    have a : (9 - 5 * m) * k = 9 * k - 5 * (k * m) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm m k]
    rw [Int.one_mul, a]
    congr 1; omega
  have f1 : (k * k + 2 * k) * (k * k - 2 * k + 1 - (5 * (k * m) - 5 * m) + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20)
      = (1 * (k * k) + 2 * k + 0) * (1 * (k * k) + (7 - 5 * m) * k + (5 * m - 8 + (10 * (m * m) - 10 * m + 20))) := by
    have a : (7 - 5 * m) * k = 7 * k - 5 * (k * m) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm m k]
    rw [Int.one_mul, a]
    congr 1 <;> omega
  have f2 : (k * k - k) * (k * k - 4 * k + 4 - (5 * (k * m) - 10 * m) + 9 * (k - 2) + 10 * (m * m) - 10 * m + 20)
      = (1 * (k * k) + (-1) * k + 0) * (1 * (k * k) + (5 - 5 * m) * k + (10 * m - 14 + (10 * (m * m) - 10 * m + 20))) := by
    have a : (5 - 5 * m) * k = 5 * k - 5 * (k * m) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm m k]
    rw [Int.one_mul, a]
    congr 1 <;> omega
  have h2mul : 2 * (k * k + 2 * k) * (k * k - 2 * k + 1 - (5 * (k * m) - 5 * m) + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20)
      = 2 * ((k * k + 2 * k) * (k * k - 2 * k + 1 - (5 * (k * m) - 5 * m) + 9 * (k - 1) + 10 * (m * m) - 10 * m + 20)) :=
    Int.mul_assoc 2 _ _
  rw [h2mul, f0, f1, f2]
  generalize 10 * (m * m) - 10 * m + 20 = M0
  have expand_poly : ∀ a b c u v w : Int,
      (a * (k * k) + b * k + c) * (u * (k * k) + v * k + w)
      = (a * u) * (k * k * k * k) + (a * v + b * u) * (k * k * k)
        + (a * w + b * v + c * u) * (k * k) + (b * w + c * v) * k + c * w := by
    intro a b c u v w
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e4 : a * (k * k) * (u * (k * k)) = (a * u) * (k * k * k * k) := by
      calc a * (k * k) * (u * (k * k)) = a * ((k * k) * (u * (k * k))) := Int.mul_assoc _ _ _
      _ = a * (u * ((k * k) * (k * k))) := by rw [Int.mul_left_comm (k * k) u (k * k)]
      _ = (a * u) * (k * k * k * k) := by simp only [Int.mul_assoc]
    have e3a : a * (k * k) * (v * k) = (a * v) * (k * k * k) := by
      calc a * (k * k) * (v * k) = a * ((k * k) * (v * k)) := Int.mul_assoc _ _ _
      _ = a * (v * (k * k * k)) := by rw [Int.mul_left_comm (k * k) v k, Int.mul_assoc k k k]
      _ = (a * v) * (k * k * k) := (Int.mul_assoc a v _).symm
    have e3b : b * k * (u * (k * k)) = (b * u) * (k * k * k) := by
      calc b * k * (u * (k * k)) = b * (k * (u * (k * k))) := Int.mul_assoc _ _ _
      _ = b * (u * (k * (k * k))) := by rw [Int.mul_left_comm k u (k * k)]
      _ = (b * u) * (k * k * k) := by rw [← Int.mul_assoc b u, ← Int.mul_assoc k k k]
    have e2a : a * (k * k) * w = (a * w) * (k * k) := by
      rw [Int.mul_comm (a * (k * k)) w, ← Int.mul_assoc, Int.mul_comm w a]
    have e2b : b * k * (v * k) = (b * v) * (k * k) := by
      calc b * k * (v * k) = b * (k * (v * k)) := Int.mul_assoc _ _ _
      _ = b * (v * (k * k)) := by rw [Int.mul_left_comm k v k]
      _ = (b * v) * (k * k) := (Int.mul_assoc b v _).symm
    have e2c : c * (u * (k * k)) = (c * u) * (k * k) := (Int.mul_assoc c u _).symm
    have e1a : b * k * w = (b * w) * k := by
      rw [Int.mul_comm (b * k) w, ← Int.mul_assoc, Int.mul_comm w b]
    have e1b : c * (v * k) = (c * v) * k := (Int.mul_assoc c v k).symm
    rw [e4, e3a, e3b, e2a, e2b, e2c, e1a, e1b]
    rw [Int.add_mul (a * v) (b * u), Int.add_mul (a * w + b * v) (c * u), Int.add_mul (a * w) (b * v), Int.add_mul (b * w) (c * v)]
    omega
  rw [expand_poly, expand_poly, expand_poly]
  have c1 : (1 * (9 - 5 * m) + 5 * 1) - 2 * (1 * (7 - 5 * m) + 2 * 1) + (1 * (5 - 5 * m) + (-1) * 1) = 0 := by omega
  have c2 : (1 * M0 + 5 * (9 - 5 * m) + 6 * 1) - 2 * (1 * (5 * m - 8 + M0) + 2 * (7 - 5 * m) + 0 * 1)
      + (1 * (10 * m - 14 + M0) + (-1) * (5 - 5 * m) + 0 * 1) = 20 := by omega
  have c3 : (5 * M0 + 6 * (9 - 5 * m)) - 2 * (2 * (5 * m - 8 + M0) + 0 * (7 - 5 * m))
      + ((-1) * (10 * m - 14 + M0) + 0 * (5 - 5 * m)) = 100 - 60 * m := by omega
  have g3 : (1 * (9 - 5 * m) + 5 * 1) * (k * k * k) - 2 * ((1 * (7 - 5 * m) + 2 * 1) * (k * k * k))
      + (1 * (5 - 5 * m) + (-1) * 1) * (k * k * k) = 0 := by
    have t : 2 * ((1 * (7 - 5 * m) + 2 * 1) * (k * k * k)) = (2 * (1 * (7 - 5 * m) + 2 * 1)) * (k * k * k) :=
      (Int.mul_assoc _ _ _).symm
    rw [t, ← Int.sub_mul, ← Int.add_mul, c1, Int.zero_mul]
  have g2 : (1 * M0 + 5 * (9 - 5 * m) + 6 * 1) * (k * k) - 2 * ((1 * (5 * m - 8 + M0) + 2 * (7 - 5 * m) + 0 * 1) * (k * k))
      + (1 * (10 * m - 14 + M0) + (-1) * (5 - 5 * m) + 0 * 1) * (k * k) = 20 * (k * k) := by
    have t : 2 * ((1 * (5 * m - 8 + M0) + 2 * (7 - 5 * m) + 0 * 1) * (k * k))
        = (2 * (1 * (5 * m - 8 + M0) + 2 * (7 - 5 * m) + 0 * 1)) * (k * k) := (Int.mul_assoc _ _ _).symm
    rw [t, ← Int.sub_mul, ← Int.add_mul, c2]
  have g1 : (5 * M0 + 6 * (9 - 5 * m)) * k - 2 * ((2 * (5 * m - 8 + M0) + 0 * (7 - 5 * m)) * k)
      + ((-1) * (10 * m - 14 + M0) + 0 * (5 - 5 * m)) * k = 100 * k - 60 * (k * m) := by
    have t : 2 * ((2 * (5 * m - 8 + M0) + 0 * (7 - 5 * m)) * k)
        = (2 * (2 * (5 * m - 8 + M0) + 0 * (7 - 5 * m))) * k := (Int.mul_assoc _ _ _).symm
    rw [t, ← Int.sub_mul, ← Int.add_mul, c3, Int.sub_mul, Int.mul_assoc, Int.mul_comm m k]
  omega
