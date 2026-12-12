-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm55_telescoping_uc2_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:22:24.84605+00:00
-- url     : https://prove2.me/submissions/52c10994-223e-4416-a06a-94c321845490

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (z g1 uc zA q_c1b u_c2 : Int)
    (hcons : uc = zA + q_c1b + u_c2)
    (hg1z : g1 ≤ z) (hmtp : g1 * uc ≤ z * q_c1b) :
    g1 * (uc * (2 * z - g1) - z * zA) ≤ z * (z * q_c1b + g1 * u_c2) := by
  have hu2 : u_c2 = uc - zA - q_c1b := by omega
  have hstep : z * (z * q_c1b + g1 * u_c2) = (z - g1) * (z * q_c1b) + g1 * (z * (uc - zA)) := by
    rw [hu2, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have p1 : (z - g1) * (z * q_c1b) = z * (z * q_c1b) - g1 * (z * q_c1b) := Int.sub_mul z g1 (z * q_c1b)
    have p2 : z * (g1 * q_c1b) = g1 * (z * q_c1b) := Int.mul_left_comm z g1 q_c1b
    have p3 : z * (g1 * uc) = g1 * (z * uc) := Int.mul_left_comm z g1 uc
    have p4 : z * (g1 * zA) = g1 * (z * zA) := Int.mul_left_comm z g1 zA
    rw [p1, p2, p3, p4]; omega
  have hlow : (z - g1) * (g1 * uc) ≤ (z - g1) * (z * q_c1b) :=
    Int.mul_le_mul_of_nonneg_left hmtp (by omega)
  have hrhs : (z - g1) * (g1 * uc) + g1 * (z * (uc - zA)) = g1 * (uc * (2 * z - g1) - z * zA) := by
    have q1 : (z - g1) * (g1 * uc) = g1 * (uc * (z - g1)) := by
      rw [Int.mul_comm (z - g1) (g1 * uc), Int.mul_assoc, Int.mul_comm uc (z - g1), Int.mul_comm (z - g1) uc]
    have q2 : z * (uc - zA) = uc * z - z * zA := by
      rw [Int.mul_sub, Int.mul_comm z uc]
    have q3 : uc * (z - g1) + (uc * z - z * zA) = uc * (2 * z - g1) - z * zA := by
      rw [Int.mul_sub, Int.mul_sub, show uc * (2 * z) = 2 * (uc * z) by rw [← Int.mul_assoc, Int.mul_comm uc 2, Int.mul_assoc]]
      omega
    rw [q1, q2, ← Int.mul_add, q3]
  omega
