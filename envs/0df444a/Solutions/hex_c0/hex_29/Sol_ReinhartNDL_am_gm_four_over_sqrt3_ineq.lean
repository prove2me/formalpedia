-- Prove2me | solution 1 for ReinhartNDL.am_gm_four_over_sqrt3_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:41:32.418623+00:00
-- url     : https://prove2.me/submissions/05c04ea2-8045-4dec-b022-27668f74ec6d

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_1a.hex_e6.Thm_ReinhartNDL_mul_interchange
import Theorems.hex_37.hex_e1.Thm_ReinhartNDL_mul_sq
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add
import Theorems.hex_37.hex_f2.Thm_ReinhartNDL_sq_nonneg_int
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub

open ReinhartNDL

theorem solution (n L : Int) (hn : 0 ≤ n) :
    16 * ((3 * n * L) * (3 * n * L)) ≤ 3 * n * ((6 * n + 2 * (L * L)) * (6 * n + 2 * (L * L))) := by
  have hid :
      3 * n * ((6 * n + 2 * (L * L)) * (6 * n + 2 * (L * L))) - 16 * ((3 * n * L) * (3 * n * L))
        = 3 * n * ((2 * (L * L) - 6 * n) * (2 * (L * L) - 6 * n)) := by
    rw [sq_add (6 * n) (2 * (L * L)), sq_sub (2 * (L * L)) (6 * n)]
    have hL : 16 * ((3 * n * L) * (3 * n * L))
        = 3 * n * (4 * ((6 * n) * (2 * (L * L)))) := by
      have ha : (3 * n * L) * (3 * n * L) = 9 * ((n * n) * (L * L)) := by
        rw [mul_sq (3 * n) L, mul_sq 3 n, Int.mul_assoc (3 * 3) (n * n) (L * L)]
        have : (3 : Int) * 3 = 9 := rfl
        rw [this]
      have hb : 4 * ((6 * n) * (2 * (L * L))) = 48 * (n * (L * L)) := by
        rw [mul_interchange 6 n 2 (L * L), ← Int.mul_assoc 4 (6 * 2) (n * (L * L))]
        have : (4 : Int) * (6 * 2) = 48 := rfl
        rw [this]
      rw [ha, hb, ← Int.mul_assoc 16 9, Int.mul_assoc 3 n (48 * (n * (L * L))),
          ← Int.mul_assoc n 48 (n * (L * L)), Int.mul_comm n 48,
          Int.mul_assoc 48 n (n * (L * L)), ← Int.mul_assoc 3 48, ← Int.mul_assoc n n (L * L)]
      have : (16 : Int) * 9 = 3 * 48 := rfl
      rw [this]
    rw [hL, ← Int.mul_sub (3 * n)]
    apply congrArg ((3 * n) * ·)
    have hc : 2 * (L * L) * (6 * n) = 6 * n * (2 * (L * L)) := Int.mul_comm _ _
    omega
  have hnn : 0 ≤ 3 * n * ((2 * (L * L) - 6 * n) * (2 * (L * L) - 6 * n)) :=
    Int.mul_nonneg (by omega) (sq_nonneg_int (2 * (L * L) - 6 * n))
  omega
