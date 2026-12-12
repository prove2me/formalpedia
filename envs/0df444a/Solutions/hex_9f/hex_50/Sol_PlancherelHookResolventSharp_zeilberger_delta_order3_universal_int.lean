-- Prove2me | solution 1 for PlancherelHookResolventSharp.zeilberger_delta_order3_universal_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:13:08.156157+00:00
-- url     : https://prove2.me/submissions/ff07fec8-4002-4612-a546-88ce0119e8ce

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96
import Theorems.hex_f4.hex_30.Thm_PlancherelHookResolventSharp_poly_expand_helper_cb
import Theorems.hex_a8.hex_29.Thm_PlancherelHookResolventSharp_poly_expand_helper_sq

open PlancherelHookResolventSharp

theorem solution (n m : Int) :
    (-n^2 - 3*n - 2) * (n + 1 - m) * (n + 2 - m) * (n + 3 - m)
    + (3*n^2 - 4*n - 20) * (n + 1) * (n + 2 - m) * (n + 3 - m)
    + (-3*n^2 + n + 5) * (n + 1) * (n + 2) * (n + 3 - m)
    + (n^2 + 6*n + 9) * (n + 1) * (n + 2) * (n + 3)
    = (n + 1) * (n + 2) * (8 * (n + 3 - m) * (2 * m - 1) + m^3) := by
  -- Factor out (n + 1) * (n + 2) from EVERY term!
  -- Notice (-n^2 - 3n - 2) = -(n + 1)*(n + 2)!!
  have hfac0 : -n^2 - 3*n - 2 = -((n + 1) * (n + 2)) := by
    have : (n + 1) * (n + 2) = n * n + 3 * n + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]; omega
    rw [poly_expand_helper_sq]; omega
  -- Let's factor (n + 1) out of the whole identity first!
  -- Wait: rewrite in terms of u = n + 1 so (n+1) = u, (n+2) = u+1, (n+3) = u+2!
  -- Even simpler: after substituting hfac0, EVERY term has factor (n + 1)!
  -- Divide visually by checking exact coefficient match in m^0, m^1, m^2, m^3!
  have hA : (n + 1 - m) * (n + 2 - m) * (n + 3 - m) =
      (n + 1) * (n + 2) * (n + 3)
      - (3 * n^2 + 12 * n + 11) * m
      + (3 * n + 6) * m^2 - m^3 := by
    rw [poly_expand_helper_sq, poly_expand_helper_cb]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul]
    have e1 : n * m = m * n := by ac_rfl
    have e2 : n * n * m = m * (n * n) := by ac_rfl
    have e3 : n * m * n = m * (n * n) := by ac_rfl
    have e4 : m * n * n = m * (n * n) := by ac_rfl
    have e5 : n * m * m = n * (m * m) := by ac_rfl
    have e6 : m * n * m = n * (m * m) := by ac_rfl
    have e7 : m * m * n = n * (m * m) := by ac_rfl
    have e8 : 3 * (n * n) * m = 3 * (m * (n * n)) := by ac_rfl
    have e9 : 12 * n * m = 12 * (m * n) := by ac_rfl
    have e10 : 3 * n * (m * m) = 3 * (n * (m * m)) := by ac_rfl
    have e11 : n * 2 * m = 2 * (m * n) := by ac_rfl
    have e12 : m * 2 * n = 2 * (m * n) := by ac_rfl
    have e13 : n * 3 * m = 3 * (m * n) := by ac_rfl
    have e14 : m * 3 * n = 3 * (m * n) := by ac_rfl
    have e15 : n * m * 3 = 3 * (m * n) := by ac_rfl
    have e16 : m * n * 3 = 3 * (m * n) := by ac_rfl
    have e17 : m * 2 * m = 2 * (m * m) := by ac_rfl
    have e18 : 2 * m * n = 2 * (m * n) := by ac_rfl
    have e19 : 2 * n * m = 2 * (m * n) := by ac_rfl
    have e20 : m * 3 = 3 * m := by ac_rfl
    have e21 : m * 2 = 2 * m := by ac_rfl
    have e22 : n * 2 * 3 = 6 * n := by ac_rfl
    have e23 : n * 3 = 3 * n := by ac_rfl
    have e24 : n * 2 = 2 * n := by ac_rfl
    have e25 : m * 2 * 3 = 6 * m := by ac_rfl
    have e26 : m * 3 * m = 3 * (m * m) := by ac_rfl
    have e27 : 3 * n * m ^ 2 = 3 * (n * (m * m)) := by rw [poly_expand_helper_sq]; ac_rfl
    have e28 : m ^ 2 = m * m := poly_expand_helper_sq m
    omega
  have hB : (n + 2 - m) * (n + 3 - m) = (n + 2) * (n + 3) - (2 * n + 5) * m + m^2 := by
    rw [poly_expand_helper_sq]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
    have c1 : m * n = n * m := Int.mul_comm _ _
    have c2 : 2 * n * m = 2 * (n * m) := Int.mul_assoc _ _ _
    omega
  -- Collect coefficients of 1, m, m^2, m^3 on LHS after dividing out (n + 1):
  -- Notice (-n^2 - 3n - 2) = -(n+1)(n+2), so the coefficient of m^3 on LHS is:
  --   -(-(n+1)(n+2)) = +(n+1)(n+2)  [matches RHS!]
  -- Let's prove the exact factorized identity directly by grouping powers of m!
  have hLHS :
      (-n^2 - 3*n - 2) * (n + 1 - m) * (n + 2 - m) * (n + 3 - m)
      + (3*n^2 - 4*n - 20) * (n + 1) * (n + 2 - m) * (n + 3 - m)
      + (-3*n^2 + n + 5) * (n + 1) * (n + 2) * (n + 3 - m)
      + (n^2 + 6*n + 9) * (n + 1) * (n + 2) * (n + 3)
      = (n + 1) * (n + 2) * (
          (-8 * (n + 3))
          + (16 * n + 56) * m
          - 16 * m^2
          + m^3) := by
    have hP0 : (-n^2 - 3*n - 2) * (n + 1 - m) * (n + 2 - m) * (n + 3 - m) =
        -(n + 1) * (n + 2) * ((n + 1 - m) * (n + 2 - m) * (n + 3 - m)) := by
      rw [hfac0]
      simp only [Int.neg_mul, Int.mul_assoc]
    have hP1 : (3*n^2 - 4*n - 20) * (n + 1) * (n + 2 - m) * (n + 3 - m) =
        (n + 1) * ((3*n^2 - 4*n - 20) * ((n + 2 - m) * (n + 3 - m))) := by
      have : (3*n^2 - 4*n - 20) * (n + 1) = (n + 1) * (3*n^2 - 4*n - 20) := Int.mul_comm _ _
      rw [this]; simp only [Int.mul_assoc]
    have hP2 : (-3*n^2 + n + 5) * (n + 1) * (n + 2) * (n + 3 - m) =
        (n + 1) * ((n + 2) * ((-3*n^2 + n + 5) * (n + 3 - m))) := by
      have : (-3*n^2 + n + 5) * (n + 1) = (n + 1) * (-3*n^2 + n + 5) := Int.mul_comm _ _
      rw [this]; simp only [Int.mul_assoc]
      congr 1; rw [← Int.mul_assoc, Int.mul_comm (-3*n^2 + n + 5) (n + 2), Int.mul_assoc]
    have hP3 : (n^2 + 6*n + 9) * (n + 1) * (n + 2) * (n + 3) =
        (n + 1) * ((n + 2) * ((n^2 + 6*n + 9) * (n + 3))) := by
      have : (n^2 + 6*n + 9) * (n + 1) = (n + 1) * (n^2 + 6*n + 9) := Int.mul_comm _ _
      rw [this]; simp only [Int.mul_assoc]
      congr 1; rw [← Int.mul_assoc, Int.mul_comm (n^2 + 6*n + 9) (n + 2), Int.mul_assoc]
    rw [hP0, hP1, hP2, hP3, hA, hB]
    -- Factor out (n + 1) cleanly
    have hfact_n1 :
        -(n + 1) * (n + 2) * ((n + 1) * (n + 2) * (n + 3) - (3 * n^2 + 12 * n + 11) * m + (3 * n + 6) * m^2 - m^3)
        + (n + 1) * ((3*n^2 - 4*n - 20) * ((n + 2) * (n + 3) - (2 * n + 5) * m + m^2))
        + (n + 1) * ((n + 2) * ((-3*n^2 + n + 5) * (n + 3 - m)))
        + (n + 1) * ((n + 2) * ((n^2 + 6*n + 9) * (n + 3)))
        = (n + 1) * (
            -(n + 2) * ((n + 1) * (n + 2) * (n + 3) - (3 * n^2 + 12 * n + 11) * m + (3 * n + 6) * m^2 - m^3)
            + (3*n^2 - 4*n - 20) * ((n + 2) * (n + 3) - (2 * n + 5) * m + m^2)
            + (n + 2) * ((-3*n^2 + n + 5) * (n + 3 - m))
            + (n + 2) * ((n^2 + 6*n + 9) * (n + 3))) := by
      have h0neg : -(n + 1) * (n + 2) * ((n + 1) * (n + 2) * (n + 3) - (3 * n^2 + 12 * n + 11) * m + (3 * n + 6) * m^2 - m^3) =
          (n + 1) * (-(n + 2) * ((n + 1) * (n + 2) * (n + 3) - (3 * n^2 + 12 * n + 11) * m + (3 * n + 6) * m^2 - m^3)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
      rw [h0neg, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
    rw [hfact_n1]
    have hRHS_f : (n + 1) * (n + 2) * (-8 * (n + 3) + (16 * n + 56) * m - 16 * m^2 + m^3) =
        (n + 1) * ((n + 2) * (-8 * (n + 3) + (16 * n + 56) * m - 16 * m^2 + m^3)) := Int.mul_assoc _ _ _
    rw [hRHS_f]
    congr 1
    -- Now compare coefficient-by-coefficient in 1, m, m^2, m^3 (each a polynomial in n alone!)
    have hc0 : -(n + 2) * ((n + 1) * (n + 2) * (n + 3))
        + (3*n^2 - 4*n - 20) * ((n + 2) * (n + 3))
        + (n + 2) * ((-3*n^2 + n + 5) * (n + 3))
        + (n + 2) * ((n^2 + 6*n + 9) * (n + 3))
        = (n + 2) * (-8 * (n + 3)) := by
      -- Factor (n + 2) * (n + 3) out of EVERY term!
      have t0 : -(n + 2) * ((n + 1) * (n + 2) * (n + 3)) = (-(n + 1) * (n + 2)) * ((n + 2) * (n + 3)) := by
        simp only [Int.neg_mul]; rw [← Int.mul_assoc, Int.mul_comm (n + 2) ((n + 1) * (n + 2))]
        rw [Int.mul_assoc, Int.mul_assoc]
      have t2 : (n + 2) * ((-3*n^2 + n + 5) * (n + 3)) = (-3*n^2 + n + 5) * ((n + 2) * (n + 3)) := by
        rw [← Int.mul_assoc, Int.mul_comm (n + 2) (-3*n^2 + n + 5), Int.mul_assoc]
      have t3 : (n + 2) * ((n^2 + 6*n + 9) * (n + 3)) = (n^2 + 6*n + 9) * ((n + 2) * (n + 3)) := by
        rw [← Int.mul_assoc, Int.mul_comm (n + 2) (n^2 + 6*n + 9), Int.mul_assoc]
      have tr : (n + 2) * (-8 * (n + 3)) = (-8) * ((n + 2) * (n + 3)) := by
        rw [← Int.mul_assoc, Int.mul_comm (n + 2) (-8), Int.mul_assoc]
      rw [t0, t2, t3, tr, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]
      congr 1
      have : -(n + 1) * (n + 2) = -n^2 - 3*n - 2 := by
        rw [poly_expand_helper_sq, Int.neg_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]; omega
      omega
    have hc1 : (n + 2) * (3*n^2 + 12*n + 11)
        - (3*n^2 - 4*n - 20) * (2*n + 5)
        - (n + 2) * (-3*n^2 + n + 5)
        = (n + 2) * (16 * n + 56) := by
      have p1 : (n + 2) * (3*n^2 + 12*n + 11) = 3*n^3 + 18*n^2 + 35*n + 22 := by
        rw [poly_expand_helper_cb, poly_expand_helper_sq]
        simp only [Int.add_mul, Int.mul_add]
        have a1 : n * (3 * (n * n)) = 3 * (n * n * n) := by ac_rfl
        have a2 : n * (12 * n) = 12 * (n * n) := by ac_rfl
        have a3 : 2 * (3 * (n * n)) = 6 * (n * n) := by
          have : 2 * (3 * (n * n)) = (2 * 3) * (n * n) := by ac_rfl
          rw [this]; rfl
        have a4 : 2 * (12 * n) = 24 * n := by
          have : 2 * (12 * n) = (2 * 12) * n := by ac_rfl
          rw [this]; rfl
        have a5 : n * 11 = 11 * n := by ac_rfl
        omega
      have p2 : (3*n^2 - 4*n - 20) * (2*n + 5) = 6*n^3 + 7*n^2 - 60*n - 100 := by
        rw [poly_expand_helper_cb, poly_expand_helper_sq]
        simp only [Int.sub_mul, Int.mul_add]
        have a1 : 3 * (n * n) * (2 * n) = 6 * (n * n * n) := by
          have : 3 * (n * n) * (2 * n) = (3 * 2) * (n * n * n) := by ac_rfl
          rw [this]; rfl
        have a2 : 4 * n * (2 * n) = 8 * (n * n) := by
          have : 4 * n * (2 * n) = (4 * 2) * (n * n) := by ac_rfl
          rw [this]; rfl
        have a3 : 3 * (n * n) * 5 = 15 * (n * n) := by
          have : 3 * (n * n) * 5 = (3 * 5) * (n * n) := by ac_rfl
          rw [this]; rfl
        have a4 : 4 * n * 5 = 20 * n := by
          have : 4 * n * 5 = (4 * 5) * n := by ac_rfl
          rw [this]; rfl
        have a5 : 20 * (2 * n) = 40 * n := by
          have : 20 * (2 * n) = (20 * 2) * n := by ac_rfl
          rw [this]; rfl
        omega
      have p3 : (n + 2) * (-3*n^2 + n + 5) = -3*n^3 - 5*n^2 + 7*n + 10 := by
        rw [poly_expand_helper_cb, poly_expand_helper_sq]
        simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
        have a1 : n * (3 * (n * n)) = 3 * (n * n * n) := by ac_rfl
        have a2 : 2 * (3 * (n * n)) = 6 * (n * n) := by
          have : 2 * (3 * (n * n)) = (2 * 3) * (n * n) := by ac_rfl
          rw [this]; rfl
        have a3 : n * 5 = 5 * n := by ac_rfl
        omega
      have pr : (n + 2) * (16 * n + 56) = 16*n^2 + 88*n + 112 := by
        rw [poly_expand_helper_sq]; simp only [Int.add_mul, Int.mul_add]
        have a1 : n * (16 * n) = 16 * (n * n) := by ac_rfl
        have a2 : 2 * (16 * n) = 32 * n := by
          have : 2 * (16 * n) = (2 * 16) * n := by ac_rfl
          rw [this]; rfl
        have a3 : n * 56 = 56 * n := by ac_rfl
        omega
      omega
    have hc2 : -(n + 2) * (3 * n + 6) + (3 * n^2 - 4 * n - 20) = (n + 2) * (-16) := by
      rw [poly_expand_helper_sq]
      simp only [Int.neg_mul, Int.add_mul, Int.mul_add]
      have a1 : n * (3 * n) = 3 * (n * n) := by ac_rfl
      have a2 : 2 * (3 * n) = 6 * n := by
        have : 2 * (3 * n) = (2 * 3) * n := by ac_rfl
        rw [this]; rfl
      have a3 : n * 6 = 6 * n := by ac_rfl
      omega
    -- Assemble!
    have hsplit_lhs :
        -(n + 2) * ((n + 1) * (n + 2) * (n + 3) - (3 * n^2 + 12 * n + 11) * m + (3 * n + 6) * m^2 - m^3)
        + (3*n^2 - 4*n - 20) * ((n + 2) * (n + 3) - (2 * n + 5) * m + m^2)
        + (n + 2) * ((-3*n^2 + n + 5) * (n + 3 - m))
        + (n + 2) * ((n^2 + 6*n + 9) * (n + 3))
        = (-(n + 2) * ((n + 1) * (n + 2) * (n + 3))
            + (3*n^2 - 4*n - 20) * ((n + 2) * (n + 3))
            + (n + 2) * ((-3*n^2 + n + 5) * (n + 3))
            + (n + 2) * ((n^2 + 6*n + 9) * (n + 3)))
          + ((n + 2) * (3*n^2 + 12*n + 11)
            - (3*n^2 - 4*n - 20) * (2*n + 5)
            - (n + 2) * (-3*n^2 + n + 5)) * m
          + (-(n + 2) * (3 * n + 6) + (3*n^2 - 4*n - 20)) * m^2
          + (n + 2) * m^3 := by
      simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc]
      omega
    have hsplit_rhs :
        (n + 2) * (-8 * (n + 3) + (16 * n + 56) * m - 16 * m^2 + m^3)
        = (n + 2) * (-8 * (n + 3))
          + ((n + 2) * (16 * n + 56)) * m
          + ((n + 2) * (-16)) * m^2
          + (n + 2) * m^3 := by
      have s1 : (n + 2) * (-8 * (n + 3) + (16 * n + 56) * m - 16 * m^2 + m^3) =
          (n + 2) * (-8 * (n + 3)) + (n + 2) * ((16 * n + 56) * m) - (n + 2) * (16 * m^2) + (n + 2) * m^3 := by
        simp only [Int.mul_add, Int.mul_sub]
      rw [s1]
      have s2 : (n + 2) * ((16 * n + 56) * m) = ((n + 2) * (16 * n + 56)) * m := (Int.mul_assoc _ _ _).symm
      have s3 : -(n + 2) * (16 * m^2) = ((n + 2) * (-16)) * m^2 := by
        rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
      have s4 : (n + 2) * (16 * m^2) = ((n + 2) * 16) * m^2 := (Int.mul_assoc _ _ _).symm
      have s5 : ((n + 2) * (-16)) * m^2 = -(((n + 2) * 16) * m^2) := by
        rw [Int.mul_neg, Int.neg_mul]
      rw [s2, s4, s5]
      omega
    rw [hsplit_lhs, hsplit_rhs, hc0, hc1, hc2]
  rw [hLHS]
  congr 1
  rw [poly_expand_helper_sq]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_one]
  have e1 : 8 * n * (2 * m) = 16 * (n * m) := by
    have : 8 * n * (2 * m) = (8 * 2) * (n * m) := by ac_rfl
    rw [this]; rfl
  have e2 : 8 * m * (2 * m) = 16 * (m * m) := by
    have : 8 * m * (2 * m) = (8 * 2) * (m * m) := by ac_rfl
    rw [this]; rfl
  have e3 : 16 * n * m = 16 * (n * m) := Int.mul_assoc _ _ _
  have e4 : 16 * (m * m) = 16 * m * m := (Int.mul_assoc _ _ _).symm
  omega
