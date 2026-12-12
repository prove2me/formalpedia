-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.concave_quad_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:23:04.318324+00:00
-- url     : https://prove2.me/submissions/ad835a3c-de71-43bd-a0bb-d7fe8436db1e

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (K M c c_lo c_hi : Int) :
    (c_hi - c_lo) * ((K + 8 * c) * (M - c))
    = (c_hi - c) * ((K + 8 * c_lo) * (M - c_lo))
    + (c - c_lo) * ((K + 8 * c_hi) * (M - c_hi))
    + 8 * ((c_hi - c) * (c - c_lo) * (c_hi - c_lo)) := by
  -- Expand as degree-2 polynomial in c: f(c) = K*M + (8*M - K)*c - 8*c^2.
  -- Linear part is exact by barycentric interpolation; quadratic excess is 8*(c_hi-c)*(c-c_lo)*(c_hi-c_lo)!
  have expand_f : ∀ u : Int, (K + 8 * u) * (M - u) = K * M + (8 * M - K) * u - 8 * (u * u) := by
    intro u
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul]
    have e1 : 8 * u * M = 8 * M * u := by rw [Int.mul_assoc, Int.mul_comm u M, ← Int.mul_assoc]
    have e2 : 8 * u * u = 8 * (u * u) := Int.mul_assoc 8 u u
    rw [e1, e2]; omega
  rw [expand_f c, expand_f c_lo, expand_f c_hi]
  -- Check constant, linear, and quadratic coefficients separately
  have hconst : (c_hi - c_lo) * (K * M) = (c_hi - c) * (K * M) + (c - c_lo) * (K * M) := by
    rw [← Int.add_mul]; congr 1; omega
  have hlin : (c_hi - c_lo) * ((8 * M - K) * c)
      = (c_hi - c) * ((8 * M - K) * c_lo) + (c - c_lo) * ((8 * M - K) * c_hi) := by
    have l1 : (c_hi - c_lo) * ((8 * M - K) * c) = (8 * M - K) * ((c_hi - c_lo) * c) := by
      rw [Int.mul_left_comm]
    have l2 : (c_hi - c) * ((8 * M - K) * c_lo) = (8 * M - K) * ((c_hi - c) * c_lo) := by
      rw [Int.mul_left_comm]
    have l3 : (c - c_lo) * ((8 * M - K) * c_hi) = (8 * M - K) * ((c - c_lo) * c_hi) := by
      rw [Int.mul_left_comm]
    rw [l1, l2, l3, ← Int.mul_add]
    congr 1
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have s1 : c_hi * c_lo = c_lo * c_hi := Int.mul_comm c_hi c_lo
    have s2 : c * c_lo = c_lo * c := Int.mul_comm c c_lo
    have s3 : c * c_hi = c_hi * c := Int.mul_comm c c_hi
    omega
  have hquad : (c_hi - c_lo) * (c * c)
      = (c_hi - c) * (c_lo * c_lo) + (c - c_lo) * (c_hi * c_hi) - (c_hi - c) * (c - c_lo) * (c_hi - c_lo) := by
    -- Verify: (c_hi - c)*(c_lo^2) + (c - c_lo)*(c_hi^2) - (c_hi - c_lo)*c^2 = (c_hi - c)*(c - c_lo)*(c_hi - c_lo)
    -- Proof: LHS = (c_hi - c)*(c_lo^2 - c^2) + (c - c_lo)*(c_hi^2 - c^2)
    --            = (c_hi - c)*(c - c_lo)*(-(c_lo + c) + (c_hi + c)) = (c_hi - c)*(c - c_lo)*(c_hi - c_lo)!
    have q1 : (c_hi - c) * (c_lo * c_lo - c * c) = - ((c_hi - c) * (c - c_lo) * (c + c_lo)) := by
      have d1 : c_lo * c_lo - c * c = - ((c - c_lo) * (c + c_lo)) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm c c_lo]; omega
      rw [d1, Int.mul_neg, Int.mul_assoc]
    have q2 : (c - c_lo) * (c_hi * c_hi - c * c) = (c_hi - c) * (c - c_lo) * (c_hi + c) := by
      have d2 : c_hi * c_hi - c * c = (c_hi - c) * (c_hi + c) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm c_hi c]; omega
      rw [d2, ← Int.mul_assoc, Int.mul_comm (c - c_lo) (c_hi - c)]
    have q3 : (c_hi - c) * (c_lo * c_lo) + (c - c_lo) * (c_hi * c_hi) - (c_hi - c_lo) * (c * c)
        = (c_hi - c) * (c_lo * c_lo - c * c) + (c - c_lo) * (c_hi * c_hi - c * c) := by
      rw [Int.mul_sub, Int.mul_sub]
      have s4 : (c_hi - c_lo) * (c * c) = (c_hi - c) * (c * c) + (c - c_lo) * (c * c) := by
        rw [← Int.add_mul]; congr 1; omega
      omega
    have q4 : - ((c_hi - c) * (c - c_lo) * (c + c_lo)) + (c_hi - c) * (c - c_lo) * (c_hi + c)
        = (c_hi - c) * (c - c_lo) * (c_hi - c_lo) := by
      have s5 : (c_hi - c) * (c - c_lo) * ((c_hi + c) - (c + c_lo))
          = (c_hi - c) * (c - c_lo) * (c_hi + c) - (c_hi - c) * (c - c_lo) * (c + c_lo) :=
        Int.mul_sub ((c_hi - c) * (c - c_lo)) (c_hi + c) (c + c_lo)
      have s6 : (c_hi + c) - (c + c_lo) = c_hi - c_lo := by omega
      rw [s6] at s5
      omega
    omega
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
  have h8 : (c_hi - c_lo) * (8 * (c * c)) = 8 * ((c_hi - c_lo) * (c * c)) := Int.mul_left_comm _ 8 _
  have h8lo : (c_hi - c) * (8 * (c_lo * c_lo)) = 8 * ((c_hi - c) * (c_lo * c_lo)) := Int.mul_left_comm _ 8 _
  have h8hi : (c - c_lo) * (8 * (c_hi * c_hi)) = 8 * ((c - c_lo) * (c_hi * c_hi)) := Int.mul_left_comm _ 8 _
  rw [h8, h8lo, h8hi, hquad, Int.mul_sub, Int.mul_add]
  omega
