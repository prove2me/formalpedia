-- Prove2me | solution 2 for Airr_86VV0F.OV97.lower_envelope_step_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:44:42.891487+00:00
-- url     : https://prove2.me/submissions/2cfe2c3c-57a7-48c3-8256-03fdca0ce2df

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) :
    (n * n - m * n) * denL n m * denL n (m - 2) +
    m * (m - 1) * numL n (m - 2) * denL n m -
    n * n * numL n m * denL n (m - 2) =
    2 * m * (m - 1) * (n - m) * n := by
  have hden : denL n m = (n + m) * (n + m - 2) + m := rfl
  have hden2 : denL n (m - 2) = (n + m - 2) * (n + m - 4) + (m - 2) := by
    unfold denL
    have e2 : n + (m - 2) - 2 = n + m - 4 := by omega
    have e1 : n + (m - 2) = n + m - 2 := by omega
    rw [e2, e1]
  have hnum : numL n m = n * (n + m - 2) := rfl
  have hnum2 : numL n (m - 2) = n * (n + m - 4) := by unfold numL; congr 1; omega
  rw [hden, hden2, hnum, hnum2]
  have hp1 : (n * n - m * n) * ((n + m) * (n + m - 2) + m) - n * n * (n * (n + m - 2)) =
      -(m * (m - 1) * n * (n + m)) := by
    have p1 : n * n - m * n = n * (n - m) := by rw [Int.mul_sub, Int.mul_comm m n]
    have p2 : (n - m) * (n + m) = n * n - m * m := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm m n]; omega
    have p3 : n * n * (n * (n + m - 2)) = n * (n * n * (n + m - 2)) := by ac_rfl
    have p4 : n * (n - m) * ((n + m) * (n + m - 2) + m) =
        n * ((n * n - m * m) * (n + m - 2) + (n - m) * m) := by
      rw [Int.mul_assoc n, Int.mul_add (n - m), ← Int.mul_assoc (n - m) (n + m), p2]
    rw [p1, p3, p4, ← Int.mul_sub n, Int.sub_mul]
    have p5 : (n * n * (n + m - 2) - m * m * (n + m - 2) + (n - m) * m) - n * n * (n + m - 2) =
        -(m * (m - 1) * (n + m)) := by
      have q1 : m * m * (n + m - 2) - (n - m) * m = m * (m * (n + m - 2) - (n - m)) := by
        rw [Int.mul_sub m, Int.mul_assoc m m, Int.mul_comm (n - m) m]
      have q2 : m * (n + m - 2) - (n - m) = (m - 1) * (n + m) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_add, Int.one_mul]; omega
      rw [Int.mul_assoc m (m - 1), ← q2, ← q1]; omega
    rw [p5, Int.mul_neg]
    have p6 : n * (m * (m - 1) * (n + m)) = m * (m - 1) * n * (n + m) := by ac_rfl
    rw [p6]
  have hcomb :
      (n * n - m * n) * ((n + m) * (n + m - 2) + m) * ((n + m - 2) * (n + m - 4) + (m - 2)) +
      m * (m - 1) * (n * (n + m - 4)) * ((n + m) * (n + m - 2) + m) -
      n * n * (n * (n + m - 2)) * ((n + m - 2) * (n + m - 4) + (m - 2)) =
      m * (m - 1) * n * (-(n + m) * ((n + m - 2) * (n + m - 4) + (m - 2)) +
                         (n + m - 4) * ((n + m) * (n + m - 2) + m)) := by
    have q1 :
        (n * n - m * n) * ((n + m) * (n + m - 2) + m) * ((n + m - 2) * (n + m - 4) + (m - 2)) -
        n * n * (n * (n + m - 2)) * ((n + m - 2) * (n + m - 4) + (m - 2)) =
        -(m * (m - 1) * n * (n + m)) * ((n + m - 2) * (n + m - 4) + (m - 2)) := by
      rw [← Int.sub_mul, hp1]
    have q2 : -(m * (m - 1) * n * (n + m)) * ((n + m - 2) * (n + m - 4) + (m - 2)) =
        m * (m - 1) * n * (-(n + m) * ((n + m - 2) * (n + m - 4) + (m - 2))) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_assoc (m * (m - 1) * n)]
    have q3 : m * (m - 1) * (n * (n + m - 4)) * ((n + m) * (n + m - 2) + m) =
        m * (m - 1) * n * ((n + m - 4) * ((n + m) * (n + m - 2) + m)) := by ac_rfl
    rw [Int.mul_add (m * (m - 1) * n), ← q2, ← q3]; omega
  rw [hcomb]
  have hbr : -(n + m) * ((n + m - 2) * (n + m - 4) + (m - 2)) +
      (n + m - 4) * ((n + m) * (n + m - 2) + m) = 2 * (n - m) := by
    rw [Int.mul_add (-(n + m)), Int.mul_add (n + m - 4), Int.neg_mul, Int.neg_mul]
    have hcancel : (n + m - 4) * ((n + m) * (n + m - 2)) = (n + m) * ((n + m - 2) * (n + m - 4)) := by ac_rfl
    rw [hcancel]
    have hlin : -((n + m) * (m - 2)) + (n + m - 4) * m = 2 * (n - m) := by
      rw [Int.mul_sub (n + m), Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_comm n m]; omega
    omega
  rw [hbr]; ac_rfl
