-- Prove2me | solution 1 for TuzaStrongInduction.thm19_parametric_farkas_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:36:22.239996+00:00
-- url     : https://prove2.me/submissions/8d0e44e2-9315-4df5-81cd-cf34a5491444

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (P : TuzaParams) (p q : Int) :
    let w0   := 12 * (107 * q - 9 * p)
    let w2   := 12 * q
    let w3   := 36 * (20 * q - 3 * p)
    let w4   := 36 * (22 * q - 3 * p)
    let w5   := 36 * (22 * q - 3 * p)
    let w8   := 60
    let w9   := 16
    let s11  := 864 * (8 * q - p)
    let s16  := 36 * (22 * q - 3 * p)
    let s17  := 36 * (22 * q - 3 * p)
    let s20  := 72 * q
    let s25  := 28 * q
    let s26  := 60 * q
    let s27  := 36 * q
    let sd   := 216 * (7 * q - p)
    -- Weighted sum of (LHS - RHS) of all 14 constraints + sd * d:
    w0 * (P.tau + P.a - 3 * P.n)
    + w2 * (32 * P.tau - 48 * P.n - 80 * P.a - 48 * P.b + 32 * P.cb - 8 * P.h1b - 3 * P.mruinb)
    + w3 * (P.tau - 3 * P.a - 3 * P.m + P.c + P.d)
    + w4 * (P.tau - 3 * P.a - 3 * P.m + 2 * P.c - P.h1 - P.k_old)
    + w5 * (P.tau - 3 * P.a - 3 * P.m + P.b - 3 * P.c + 2 * P.d - P.r + P.h)
    + w8 * (q * P.tau - 3 * q * P.a - (2 * q - p) * P.b - p * P.m - q * (3 * P.cb - 2 * P.db + P.rb - P.hb))
    + w9 * (3 * q * P.tau - 9 * q * P.a - 3 * (2 * q - p) * P.b - 3 * p * P.m - q * (6 * P.cb + 8 * P.db - 2 * P.rb))
    + s11 * (P.a + P.m - P.n)
    + s16 * (P.r - P.d)
    + s17 * (P.h1 + P.k_old - P.h)
    + s20 * (P.c - P.cb)
    + s25 * (P.rb - P.db)
    + s26 * (P.h1b - P.hb)
    + s27 * (P.h1b + P.db + P.mruinb - P.cb)
    - sd * P.d
    = 48 * (85 * q - 9 * p) * P.tau - 108 * (105 * q - 11 * p) * P.n := by
  -- Proof by checking that the linear combination in each variable cancels identically!
  dsimp only
  -- Split by grouping each variable via elementary Int ring identities (no Mathlib needed!)
  -- Let's rewrite using a clean helper that proves equality of linear forms in (P.n..P.mruinb)
  have htau :
      12 * (107 * q - 9 * p) * P.tau + 12 * q * (32 * P.tau)
      + 36 * (20 * q - 3 * p) * P.tau + 36 * (22 * q - 3 * p) * P.tau
      + 36 * (22 * q - 3 * p) * P.tau + 60 * (q * P.tau) + 16 * (3 * q * P.tau)
      = 48 * (85 * q - 9 * p) * P.tau := by
    have hc : 12 * (107 * q - 9 * p) + 12 * q * 32 + 36 * (20 * q - 3 * p)
              + 36 * (22 * q - 3 * p) + 36 * (22 * q - 3 * p) + 60 * q + 16 * (3 * q)
              = 48 * (85 * q - 9 * p) := by omega
    calc
      12 * (107 * q - 9 * p) * P.tau + 12 * q * (32 * P.tau)
        + 36 * (20 * q - 3 * p) * P.tau + 36 * (22 * q - 3 * p) * P.tau
        + 36 * (22 * q - 3 * p) * P.tau + 60 * (q * P.tau) + 16 * (3 * q * P.tau)
        = (12 * (107 * q - 9 * p) + 12 * q * 32 + 36 * (20 * q - 3 * p)
           + 36 * (22 * q - 3 * p) + 36 * (22 * q - 3 * p) + 60 * q + 16 * (3 * q)) * P.tau := by
          simp only [Int.add_mul, Int.mul_assoc]
      _ = 48 * (85 * q - 9 * p) * P.tau := by rw [hc]
  have hn :
      12 * (107 * q - 9 * p) * (3 * P.n) + 12 * q * (48 * P.n) + 864 * (8 * q - p) * P.n
      = 108 * (105 * q - 11 * p) * P.n := by
    have hc : 12 * (107 * q - 9 * p) * 3 + 12 * q * 48 + 864 * (8 * q - p)
              = 108 * (105 * q - 11 * p) := by omega
    calc
      12 * (107 * q - 9 * p) * (3 * P.n) + 12 * q * (48 * P.n) + 864 * (8 * q - p) * P.n
        = (12 * (107 * q - 9 * p) * 3 + 12 * q * 48 + 864 * (8 * q - p)) * P.n := by
          simp only [Int.add_mul, Int.mul_assoc]
      _ = 108 * (105 * q - 11 * p) * P.n := by rw [hc]
  have ha :
      12 * (107 * q - 9 * p) * P.a - 12 * q * (80 * P.a)
      - 36 * (20 * q - 3 * p) * (3 * P.a) - 36 * (22 * q - 3 * p) * (3 * P.a)
      - 36 * (22 * q - 3 * p) * (3 * P.a) - 60 * (3 * q * P.a) - 16 * (9 * q * P.a)
      + 864 * (8 * q - p) * P.a = 0 := by
    have hc : 12 * (107 * q - 9 * p) - 12 * q * 80
              - 36 * (20 * q - 3 * p) * 3 - 36 * (22 * q - 3 * p) * 3
              - 36 * (22 * q - 3 * p) * 3 - 60 * (3 * q) - 16 * (9 * q)
              + 864 * (8 * q - p) = 0 := by omega
    calc
      12 * (107 * q - 9 * p) * P.a - 12 * q * (80 * P.a)
        - 36 * (20 * q - 3 * p) * (3 * P.a) - 36 * (22 * q - 3 * p) * (3 * P.a)
        - 36 * (22 * q - 3 * p) * (3 * P.a) - 60 * (3 * q * P.a) - 16 * (9 * q * P.a)
        + 864 * (8 * q - p) * P.a
        = (12 * (107 * q - 9 * p) - 12 * q * 80
           - 36 * (20 * q - 3 * p) * 3 - 36 * (22 * q - 3 * p) * 3
           - 36 * (22 * q - 3 * p) * 3 - 60 * (3 * q) - 16 * (9 * q)
           + 864 * (8 * q - p)) * P.a := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hb :
      -(12 * q * (48 * P.b)) + 36 * (22 * q - 3 * p) * P.b
      - 60 * ((2 * q - p) * P.b) - 16 * (3 * (2 * q - p) * P.b) = 0 := by
    have hc : -(12 * q * 48) + 36 * (22 * q - 3 * p)
              - 60 * (2 * q - p) - 16 * (3 * (2 * q - p)) = 0 := by omega
    calc
      -(12 * q * (48 * P.b)) + 36 * (22 * q - 3 * p) * P.b
        - 60 * ((2 * q - p) * P.b) - 16 * (3 * (2 * q - p) * P.b)
        = (-(12 * q * 48) + 36 * (22 * q - 3 * p)
           - 60 * (2 * q - p) - 16 * (3 * (2 * q - p))) * P.b := by
          simp only [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hm :
      -(36 * (20 * q - 3 * p) * (3 * P.m)) - 36 * (22 * q - 3 * p) * (3 * P.m)
      - 36 * (22 * q - 3 * p) * (3 * P.m) - 60 * (p * P.m) - 16 * (3 * p * P.m)
      + 864 * (8 * q - p) * P.m = 0 := by
    have hc : -(36 * (20 * q - 3 * p) * 3) - 36 * (22 * q - 3 * p) * 3
              - 36 * (22 * q - 3 * p) * 3 - 60 * p - 16 * (3 * p)
              + 864 * (8 * q - p) = 0 := by omega
    calc
      -(36 * (20 * q - 3 * p) * (3 * P.m)) - 36 * (22 * q - 3 * p) * (3 * P.m)
        - 36 * (22 * q - 3 * p) * (3 * P.m) - 60 * (p * P.m) - 16 * (3 * p * P.m)
        + 864 * (8 * q - p) * P.m
        = (-(36 * (20 * q - 3 * p) * 3) - 36 * (22 * q - 3 * p) * 3
           - 36 * (22 * q - 3 * p) * 3 - 60 * p - 16 * (3 * p)
           + 864 * (8 * q - p)) * P.m := by
          simp only [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hc_v :
      36 * (20 * q - 3 * p) * P.c + 36 * (22 * q - 3 * p) * (2 * P.c)
      - 36 * (22 * q - 3 * p) * (3 * P.c) + 72 * q * P.c = 0 := by
    have hc : 36 * (20 * q - 3 * p) + 36 * (22 * q - 3 * p) * 2
              - 36 * (22 * q - 3 * p) * 3 + 72 * q = 0 := by omega
    calc
      36 * (20 * q - 3 * p) * P.c + 36 * (22 * q - 3 * p) * (2 * P.c)
        - 36 * (22 * q - 3 * p) * (3 * P.c) + 72 * q * P.c
        = (36 * (20 * q - 3 * p) + 36 * (22 * q - 3 * p) * 2
           - 36 * (22 * q - 3 * p) * 3 + 72 * q) * P.c := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hd_v :
      36 * (20 * q - 3 * p) * P.d + 36 * (22 * q - 3 * p) * (2 * P.d)
      - 36 * (22 * q - 3 * p) * P.d - 216 * (7 * q - p) * P.d = 0 := by
    have hc : 36 * (20 * q - 3 * p) + 36 * (22 * q - 3 * p) * 2
              - 36 * (22 * q - 3 * p) - 216 * (7 * q - p) = 0 := by omega
    calc
      36 * (20 * q - 3 * p) * P.d + 36 * (22 * q - 3 * p) * (2 * P.d)
        - 36 * (22 * q - 3 * p) * P.d - 216 * (7 * q - p) * P.d
        = (36 * (20 * q - 3 * p) + 36 * (22 * q - 3 * p) * 2
           - 36 * (22 * q - 3 * p) - 216 * (7 * q - p)) * P.d := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hcb_v :
      12 * q * (32 * P.cb) - 60 * (q * (3 * P.cb)) - 16 * (q * (6 * P.cb))
      - 72 * q * P.cb - 36 * q * P.cb = 0 := by
    have hc : 12 * q * 32 - 60 * (q * 3) - 16 * (q * 6) - 72 * q - 36 * q = 0 := by omega
    calc
      12 * q * (32 * P.cb) - 60 * (q * (3 * P.cb)) - 16 * (q * (6 * P.cb))
        - 72 * q * P.cb - 36 * q * P.cb
        = (12 * q * 32 - 60 * (q * 3) - 16 * (q * 6) - 72 * q - 36 * q) * P.cb := by
          simp only [Int.sub_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hdb_v :
      60 * (q * (2 * P.db)) - 16 * (q * (8 * P.db)) - 28 * q * P.db + 36 * q * P.db = 0 := by
    have hc : 60 * (q * 2) - 16 * (q * 8) - 28 * q + 36 * q = 0 := by omega
    calc
      60 * (q * (2 * P.db)) - 16 * (q * (8 * P.db)) - 28 * q * P.db + 36 * q * P.db
        = (60 * (q * 2) - 16 * (q * 8) - 28 * q + 36 * q) * P.db := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hrb_v :
      -(60 * (q * P.rb)) + 16 * (q * (2 * P.rb)) + 28 * q * P.rb = 0 := by
    have hc : -(60 * q) + 16 * (q * 2) + 28 * q = 0 := by omega
    calc
      -(60 * (q * P.rb)) + 16 * (q * (2 * P.rb)) + 28 * q * P.rb
        = (-(60 * q) + 16 * (q * 2) + 28 * q) * P.rb := by
          simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hh1b_v :
      -(12 * q * (8 * P.h1b)) + 60 * q * P.h1b + 36 * q * P.h1b = 0 := by
    have hc : -(12 * q * 8) + 60 * q + 36 * q = 0 := by omega
    calc
      -(12 * q * (8 * P.h1b)) + 60 * q * P.h1b + 36 * q * P.h1b
        = (-(12 * q * 8) + 60 * q + 36 * q) * P.h1b := by
          simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  have hmrb_v :
      -(12 * q * (3 * P.mruinb)) + 36 * q * P.mruinb = 0 := by
    have hc : -(12 * q * 3) + 36 * q = 0 := by omega
    calc
      -(12 * q * (3 * P.mruinb)) + 36 * q * P.mruinb
        = (-(12 * q * 3) + 36 * q) * P.mruinb := by
          simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
      _ = 0 := by rw [hc, Int.zero_mul]
  -- Expand each of the 15 rows strictly linearly in P's fields without expanding (q, p) factors:
  let W0 := 12 * (107 * q - 9 * p)
  let W2 := 12 * q
  let W3 := 36 * (20 * q - 3 * p)
  let W4 := 36 * (22 * q - 3 * p)
  let S11 := 864 * (8 * q - p)
  let SD := 216 * (7 * q - p)
  have r0 : W0 * (P.tau + P.a - 3 * P.n) = W0 * P.tau + W0 * P.a - W0 * (3 * P.n) := by
    rw [Int.mul_sub, Int.mul_add]
  have r2 : W2 * (32 * P.tau - 48 * P.n - 80 * P.a - 48 * P.b + 32 * P.cb - 8 * P.h1b - 3 * P.mruinb)
      = W2 * (32 * P.tau) - W2 * (48 * P.n) - W2 * (80 * P.a) - W2 * (48 * P.b)
        + W2 * (32 * P.cb) - W2 * (8 * P.h1b) - W2 * (3 * P.mruinb) := by
    simp only [Int.mul_add, Int.mul_sub]
  have r3 : W3 * (P.tau - 3 * P.a - 3 * P.m + P.c + P.d)
      = W3 * P.tau - W3 * (3 * P.a) - W3 * (3 * P.m) + W3 * P.c + W3 * P.d := by
    simp only [Int.mul_add, Int.mul_sub]
  have r4 : W4 * (P.tau - 3 * P.a - 3 * P.m + 2 * P.c - P.h1 - P.k_old)
      = W4 * P.tau - W4 * (3 * P.a) - W4 * (3 * P.m) + W4 * (2 * P.c) - W4 * P.h1 - W4 * P.k_old := by
    simp only [Int.mul_add, Int.mul_sub]
  have r5 : W4 * (P.tau - 3 * P.a - 3 * P.m + P.b - 3 * P.c + 2 * P.d - P.r + P.h)
      = W4 * P.tau - W4 * (3 * P.a) - W4 * (3 * P.m) + W4 * P.b
        - W4 * (3 * P.c) + W4 * (2 * P.d) - W4 * P.r + W4 * P.h := by
    simp only [Int.mul_add, Int.mul_sub]
  have r8 : 60 * (q * P.tau - 3 * q * P.a - (2 * q - p) * P.b - p * P.m - q * (3 * P.cb - 2 * P.db + P.rb - P.hb))
      = 60 * (q * P.tau) - 60 * (3 * q * P.a) - 60 * ((2 * q - p) * P.b) - 60 * (p * P.m)
        - 60 * (q * (3 * P.cb)) + 60 * (q * (2 * P.db)) - 60 * (q * P.rb) + 60 * (q * P.hb) := by
    have tq : q * (3 * P.cb - 2 * P.db + P.rb - P.hb)
              = q * (3 * P.cb) - q * (2 * P.db) + q * P.rb - q * P.hb := by
      simp only [Int.mul_add, Int.mul_sub]
    rw [tq]; simp only [Int.mul_add, Int.mul_sub]; omega
  have r9 : 16 * (3 * q * P.tau - 9 * q * P.a - 3 * (2 * q - p) * P.b - 3 * p * P.m - q * (6 * P.cb + 8 * P.db - 2 * P.rb))
      = 16 * (3 * q * P.tau) - 16 * (9 * q * P.a) - 16 * (3 * (2 * q - p) * P.b) - 16 * (3 * p * P.m)
        - 16 * (q * (6 * P.cb)) - 16 * (q * (8 * P.db)) + 16 * (q * (2 * P.rb)) := by
    have tq : q * (6 * P.cb + 8 * P.db - 2 * P.rb)
              = q * (6 * P.cb) + q * (8 * P.db) - q * (2 * P.rb) := by
      simp only [Int.mul_add, Int.mul_sub]
    rw [tq]; simp only [Int.mul_add, Int.mul_sub]; omega
  have r11 : S11 * (P.a + P.m - P.n) = S11 * P.a + S11 * P.m - S11 * P.n := by
    rw [Int.mul_sub, Int.mul_add]
  have r16 : W4 * (P.r - P.d) = W4 * P.r - W4 * P.d := Int.mul_sub _ _ _
  have r17 : W4 * (P.h1 + P.k_old - P.h) = W4 * P.h1 + W4 * P.k_old - W4 * P.h := by
    rw [Int.mul_sub, Int.mul_add]
  have r20 : 72 * q * (P.c - P.cb) = 72 * q * P.c - 72 * q * P.cb := Int.mul_sub _ _ _
  have r25 : 28 * q * (P.rb - P.db) = 28 * q * P.rb - 28 * q * P.db := Int.mul_sub _ _ _
  have r26 : 60 * q * (P.h1b - P.hb) = 60 * q * P.h1b - 60 * q * P.hb := Int.mul_sub _ _ _
  have r27 : 36 * q * (P.h1b + P.db + P.mruinb - P.cb)
      = 36 * q * P.h1b + 36 * q * P.db + 36 * q * P.mruinb - 36 * q * P.cb := by
    simp only [Int.mul_add, Int.mul_sub]
  have hhb_eq : 60 * (q * P.hb) = 60 * q * P.hb := (Int.mul_assoc 60 q P.hb).symm
  change W0 * (P.tau + P.a - 3 * P.n)
    + W2 * (32 * P.tau - 48 * P.n - 80 * P.a - 48 * P.b + 32 * P.cb - 8 * P.h1b - 3 * P.mruinb)
    + W3 * (P.tau - 3 * P.a - 3 * P.m + P.c + P.d)
    + W4 * (P.tau - 3 * P.a - 3 * P.m + 2 * P.c - P.h1 - P.k_old)
    + W4 * (P.tau - 3 * P.a - 3 * P.m + P.b - 3 * P.c + 2 * P.d - P.r + P.h)
    + 60 * (q * P.tau - 3 * q * P.a - (2 * q - p) * P.b - p * P.m - q * (3 * P.cb - 2 * P.db + P.rb - P.hb))
    + 16 * (3 * q * P.tau - 9 * q * P.a - 3 * (2 * q - p) * P.b - 3 * p * P.m - q * (6 * P.cb + 8 * P.db - 2 * P.rb))
    + S11 * (P.a + P.m - P.n)
    + W4 * (P.r - P.d)
    + W4 * (P.h1 + P.k_old - P.h)
    + 72 * q * (P.c - P.cb)
    + 28 * q * (P.rb - P.db)
    + 60 * q * (P.h1b - P.hb)
    + 36 * q * (P.h1b + P.db + P.mruinb - P.cb)
    - SD * P.d
    = 48 * (85 * q - 9 * p) * P.tau - 108 * (105 * q - 11 * p) * P.n
  rw [r0, r2, r3, r4, r5, r8, r9, r11, r16, r17, r20, r25, r26, r27, hhb_eq]
  dsimp only [W0, W2, W3, W4, S11, SD]
  omega
