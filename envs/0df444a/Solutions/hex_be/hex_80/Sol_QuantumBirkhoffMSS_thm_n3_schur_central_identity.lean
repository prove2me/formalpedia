-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n3_schur_central_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:38:13.196222+00:00
-- url     : https://prove2.me/submissions/bf4a6e0d-efc0-41b4-a043-f9eb914bfcd4

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
import Theorems.hex_f2.hex_86.Thm_QuantumBirkhoffMSS_sum_cubes_zero

open QuantumBirkhoffMSS

theorem solution (a b c : Int) :
    let p1 := c + a
    let p2 := c + b
    let p3 := c
    let S := p1 + p2 + p3
    let h1 := 3 * p1 - S
    let h2 := 3 * p2 - S
    let h3 := 3 * p3 - S
    54 * (p1 * (p1 - p2) * (p1 - p3) + p2 * (p2 - p3) * (p2 - p1) + p3 * (p3 - p1) * (p3 - p2)) =
    3 * S * (h1 * h1 + h2 * h2 + h3 * h3) + 6 * (h1 * h1 * h1 + h2 * h2 * h2 + h3 * h3 * h3) := by
  dsimp only
  have hh1 : 3 * (c + a) - (c + a + (c + b) + c) = 2 * a - b := by omega
  have hh2 : 3 * (c + b) - (c + a + (c + b) + c) = 2 * b - a := by omega
  have hh3 : 3 * c - (c + a + (c + b) + c) = -(a + b) := by omega
  have hS : c + a + (c + b) + c = 3 * c + a + b := by omega
  have hd12 : c + a - (c + b) = a - b := by omega
  have hd13 : c + a - c = a := by omega
  have hd23 : c + b - c = b := by omega
  have hd21 : c + b - (c + a) = -(a - b) := by omega
  have hd31 : c - (c + a) = -a := by omega
  have hd32 : c - (c + b) = -b := by omega
  rw [hh1, hh2, hh3, hS, hd12, hd13, hd23, hd21, hd31, hd32]
  have hsq : (2 * a - b) * (2 * a - b) + (2 * b - a) * (2 * b - a) + (-(a + b)) * (-(a + b)) =
      6 * (a * a - a * b + b * b) := by
    have s1 : (2 * a - b) * (2 * a - b) = 4 * (a * a) - 4 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (2 * a) * (2 * a) = 4 * (a * a) := by
        rw [Int.mul_assoc 2 a (2 * a), Int.mul_comm a (2 * a), Int.mul_assoc 2 a a,
            ← Int.mul_assoc 2 2 (a * a)]; rfl
      have e2 : (2 * a) * b = 2 * (a * b) := Int.mul_assoc 2 a b
      have e3 : b * (2 * a) = 2 * (a * b) := by rw [Int.mul_comm, Int.mul_assoc]
      rw [e1, e2, e3]; omega
    have s2 : (2 * b - a) * (2 * b - a) = 4 * (b * b) - 4 * (a * b) + a * a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (2 * b) * (2 * b) = 4 * (b * b) := by
        rw [Int.mul_assoc 2 b (2 * b), Int.mul_comm b (2 * b), Int.mul_assoc 2 b b,
            ← Int.mul_assoc 2 2 (b * b)]; rfl
      have e2 : (2 * b) * a = 2 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
      have e3 : a * (2 * b) = 2 * (a * b) := by rw [Int.mul_comm, Int.mul_assoc, Int.mul_comm b a]
      rw [e1, e2, e3]; omega
    have s3 : (-(a + b)) * (-(a + b)) = a * a + 2 * (a * b) + b * b := by
      rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    rw [s1, s2, s3]; omega
  have hcub : (2 * a - b) * (2 * a - b) * (2 * a - b) + (2 * b - a) * (2 * b - a) * (2 * b - a) +
      (-(a + b)) * (-(a + b)) * (-(a + b)) =
      3 * (2 * a - b) * (2 * b - a) * (-(a + b)) := by
    have hsum : -(a + b) = -((2 * a - b) + (2 * b - a)) := by omega
    rw [hsum]
    exact sum_cubes_zero (2 * a - b) (2 * b - a)
  rw [hsq, hcub]
  have hlhs : (c + a) * (a - b) * a + (c + b) * b * -(a - b) + c * -a * -b =
      c * (a * a - a * b + b * b) + (a * a * a - a * a * b - a * (b * b) + b * b * b) := by
    have p1 : (c + a) * (a - b) * a = c * (a * a) - c * (a * b) + a * a * a - a * a * b := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have f1 : c * a * a = c * (a * a) := Int.mul_assoc c a a
      have f2 : c * b * a = c * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
      have f3 : a * b * a = a * a * b := by rw [Int.mul_assoc, Int.mul_comm b a, ← Int.mul_assoc]
      rw [f1, f2, f3]; omega
    have p2 : (c + b) * b * -(a - b) = -(c * (a * b)) + c * (b * b) - a * (b * b) + b * b * b := by
      rw [Int.add_mul, Int.mul_neg, Int.mul_sub, Int.add_mul, Int.add_mul]
      have f1 : c * b * a = c * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
      have f2 : c * b * b = c * (b * b) := Int.mul_assoc c b b
      have f3 : b * b * a = a * (b * b) := Int.mul_comm (b * b) a
      rw [f1, f2, f3]; omega
    have p3 : c * -a * -b = c * (a * b) := by
      rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
    rw [p1, p2, p3, Int.mul_add, Int.mul_sub]; omega
  have hrhs1 : 3 * (3 * c + a + b) * (6 * (a * a - a * b + b * b)) =
      54 * (c * (a * a - a * b + b * b)) + 18 * (a * a * a + b * b * b) := by
    have hfac : (a + b) * (a * a - a * b + b * b) = a * a * a + b * b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have f1 : a * (a * b) = a * a * b := (Int.mul_assoc a a b).symm
      have f2 : b * (a * a) = a * a * b := Int.mul_comm b (a * a)
      have f3 : b * (a * b) = a * (b * b) := by rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
      have f4 : a * (a * a) = a * a * a := (Int.mul_assoc a a a).symm
      have f5 : b * (b * b) = b * b * b := (Int.mul_assoc b b b).symm
      rw [f1, f2, f3, f4, f5]; omega
    have hm : 3 * (3 * c + a + b) = 9 * c + 3 * (a + b) := by omega
    rw [hm, Int.add_mul]
    have p1 : 9 * c * (6 * (a * a - a * b + b * b)) = 54 * (c * (a * a - a * b + b * b)) := by
      generalize hq : (a * a - a * b + b * b) = q
      rw [Int.mul_assoc 9 c (6 * q), Int.mul_comm c (6 * q), Int.mul_assoc 6 q c,
          ← Int.mul_assoc 9 6 (q * c), Int.mul_comm q c]; rfl
    have p2 : 3 * (a + b) * (6 * (a * a - a * b + b * b)) = 18 * ((a + b) * (a * a - a * b + b * b)) := by
      generalize hq : (a * a - a * b + b * b) = q
      generalize hs : (a + b) = s
      rw [Int.mul_assoc 3 s (6 * q), Int.mul_comm s (6 * q), Int.mul_assoc 6 q s,
          ← Int.mul_assoc 3 6 (q * s), Int.mul_comm q s]; rfl
    rw [p1, p2, hfac]
  have hrhs2 : 6 * (3 * (2 * a - b) * (2 * b - a) * -(a + b)) =
      36 * (a * a * a + b * b * b) - 54 * (a * a * b + a * (b * b)) := by
    have hprod : (2 * a - b) * (2 * b - a) = 5 * (a * b) - 2 * (a * a) - 2 * (b * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (2 * a) * (2 * b) = 4 * (a * b) := by
        rw [Int.mul_assoc 2 a (2 * b), Int.mul_comm a (2 * b), Int.mul_assoc 2 b a,
            ← Int.mul_assoc 2 2 (b * a), Int.mul_comm b a]; rfl
      have e2 : (2 * a) * a = 2 * (a * a) := Int.mul_assoc 2 a a
      have e3 : b * (2 * b) = 2 * (b * b) := by rw [Int.mul_comm, Int.mul_assoc]
      have e4 : b * a = a * b := Int.mul_comm b a
      rw [e1, e2, e3, e4]; omega
    have h1 : (2 * a - b) * (2 * b - a) * -(a + b) =
        2 * (a * a * a + b * b * b) - 3 * (a * a * b + a * (b * b)) := by
      rw [hprod, Int.mul_neg, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have f1 : 5 * (a * b) * a = 5 * (a * a * b) := by
        rw [Int.mul_assoc 5, Int.mul_assoc a b a, Int.mul_comm b a, ← Int.mul_assoc a a b]
      have f2 : 5 * (a * b) * b = 5 * (a * (b * b)) := by
        rw [Int.mul_assoc 5, Int.mul_assoc a b b]
      have f3 : 2 * (a * a) * a = 2 * (a * a * a) := Int.mul_assoc 2 (a * a) a
      have f4 : 2 * (a * a) * b = 2 * (a * a * b) := Int.mul_assoc 2 (a * a) b
      have f5 : 2 * (b * b) * a = 2 * (a * (b * b)) := by rw [Int.mul_assoc 2, Int.mul_comm (b * b) a]
      have f6 : 2 * (b * b) * b = 2 * (b * b * b) := Int.mul_assoc 2 (b * b) b
      rw [f1, f2, f3, f4, f5, f6]; omega
    have hsc : 6 * (3 * (2 * a - b) * (2 * b - a) * -(a + b)) =
        18 * ((2 * a - b) * (2 * b - a) * -(a + b)) := by
      rw [Int.mul_assoc 3 (2*a-b) (2*b-a), Int.mul_assoc 3 ((2*a-b)*(2*b-a)) (-(a+b)),
          ← Int.mul_assoc 6 3]; rfl
    rw [hsc, h1]; omega
  rw [hlhs, hrhs1, hrhs2]; omega
