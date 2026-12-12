-- Prove2me | solution 2 for Airr_86VV0F.OV97.upper_envelope_step_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:46:15.126599+00:00
-- url     : https://prove2.me/submissions/e83e6559-1d98-4856-b327-bcbb70b031bb

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) :
    n * n * numU n m * denU n (m - 2) -
    ((n * n - m * n) * denU n m * denU n (m - 2) +
     m * (m - 1) * numU n (m - 2) * denU n m) =
    2 * m * n * (6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m) := by
  have hden : denU n m = (n + m) * (3 * n + 3 * m - 2) + 3 * m := rfl
  have hden2 : denU n (m - 2) = (n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2) := by
    unfold denU
    have e1 : n + (m - 2) = n + m - 2 := by omega
    have e2 : 3 * n + 3 * (m - 2) - 2 = 3 * n + 3 * m - 8 := by omega
    rw [e1, e2]
  have hnum : numU n m = n * (3 * n + 3 * m - 2) := rfl
  have hnum2 : numU n (m - 2) = n * (3 * n + 3 * m - 8) := by unfold numU; congr 1; omega
  rw [hden, hden2, hnum, hnum2]
  have hp1 : n * n * (n * (3 * n + 3 * m - 2)) - (n * n - m * n) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) =
      m * n * (m * (3 * n + 3 * m - 2) - 3 * (n - m)) := by
    have d1 : n * n - m * n = n * (n - m) := by rw [Int.mul_sub, Int.mul_comm m n]
    have d2 : (n - m) * (n + m) = n * n - m * m := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm m n]; omega
    have d3 : n * n * (n * (3 * n + 3 * m - 2)) = n * (n * n * (3 * n + 3 * m - 2)) := by ac_rfl
    have d4 : n * (n - m) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) =
        n * ((n * n - m * m) * (3 * n + 3 * m - 2) + (n - m) * (3 * m)) := by
      rw [Int.mul_assoc n, Int.mul_add (n - m), ← Int.mul_assoc (n - m) (n + m), d2]
    rw [d1, d3, d4, ← Int.mul_sub n, Int.sub_mul]
    have d5 : n * n * (3 * n + 3 * m - 2) -
        (n * n * (3 * n + 3 * m - 2) - m * m * (3 * n + 3 * m - 2) + (n - m) * (3 * m)) =
        m * (m * (3 * n + 3 * m - 2) - 3 * (n - m)) := by
      have c1 : m * m * (3 * n + 3 * m - 2) = m * (m * (3 * n + 3 * m - 2)) := by ac_rfl
      have c2 : (n - m) * (3 * m) = m * (3 * (n - m)) := by ac_rfl
      rw [Int.mul_sub m, ← c1, ← c2]; omega
    rw [d5]; ac_rfl
  have hfac :
      n * n * (n * (3 * n + 3 * m - 2)) * ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) -
      ((n * n - m * n) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) *
       ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) +
       m * (m - 1) * (n * (3 * n + 3 * m - 8)) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m)) =
      m * n * ((m * (3 * n + 3 * m - 2) - 3 * (n - m)) *
                 ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) -
               (m - 1) * (3 * n + 3 * m - 8) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m)) := by
    have q1 :
        n * n * (n * (3 * n + 3 * m - 2)) * ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) -
        (n * n - m * n) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) *
          ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) =
        m * n * ((m * (3 * n + 3 * m - 2) - 3 * (n - m)) *
                 ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2))) := by
      rw [← Int.sub_mul, hp1]; ac_rfl
    have q2 :
        m * (m - 1) * (n * (3 * n + 3 * m - 8)) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) =
        m * n * ((m - 1) * (3 * n + 3 * m - 8) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m)) := by ac_rfl
    rw [Int.mul_sub (m * n), ← q1, ← q2]; omega
  rw [hfac]
  have hinner :
      (m * (3 * n + 3 * m - 2) - 3 * (n - m)) *
        ((n + m - 2) * (3 * n + 3 * m - 8) + 3 * (m - 2)) -
      (m - 1) * (3 * n + 3 * m - 8) * ((n + m) * (3 * n + 3 * m - 2) + 3 * m) =
      2 * (6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m) := by
    let S := n + m
    have h1 : 3 * n + 3 * m - 2 = 3 * S - 2 := by omega
    have h2 : 3 * n + 3 * m - 8 = 3 * S - 8 := by omega
    have h3 : n - m = S - 2 * m := by omega
    have hlead : m * (3 * n + 3 * m - 2) - 3 * (n - m) =
        (m - 1) * (3 * S - 2) + (6 * m - 2) := by
      rw [h1, h3, Int.sub_mul, Int.one_mul]; omega
    rw [hlead, h1, h2]
    change ((m - 1) * (3 * S - 2) + (6 * m - 2)) * ((S - 2) * (3 * S - 8) + 3 * (m - 2)) -
           (m - 1) * (3 * S - 8) * (S * (3 * S - 2) + 3 * m) =
           2 * (6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m)
    have p1 : ((m - 1) * (3 * S - 2) + (6 * m - 2)) * ((S - 2) * (3 * S - 8) + 3 * (m - 2)) =
        ((m - 1) * (3 * S - 2)) * (S * (3 * S - 8)) -
        2 * ((m - 1) * (3 * S - 2) * (3 * S - 8)) +
        3 * (m - 2) * ((m - 1) * (3 * S - 2)) +
        (6 * m - 2) * ((S - 2) * (3 * S - 8)) +
        (6 * m - 2) * (3 * (m - 2)) := by
      have hs : (S - 2) * (3 * S - 8) = S * (3 * S - 8) - 2 * (3 * S - 8) := Int.sub_mul S 2 _
      have hc1 : (m - 1) * (3 * S - 2) * (2 * (3 * S - 8)) = 2 * ((m - 1) * (3 * S - 2) * (3 * S - 8)) := by ac_rfl
      have hc2 : (m - 1) * (3 * S - 2) * (3 * (m - 2)) = 3 * (m - 2) * ((m - 1) * (3 * S - 2)) := by ac_rfl
      rw [Int.add_mul, Int.mul_add ((m - 1) * (3 * S - 2)), Int.mul_add (6 * m - 2),
          hs, Int.mul_sub ((m - 1) * (3 * S - 2)), hc1, hc2, ← hs]; omega
    have p2 : (m - 1) * (3 * S - 8) * (S * (3 * S - 2) + 3 * m) =
        ((m - 1) * (3 * S - 2)) * (S * (3 * S - 8)) +
        3 * m * ((m - 1) * (3 * S - 8)) := by
      rw [Int.mul_add]
      have hc1 : (m - 1) * (3 * S - 8) * (S * (3 * S - 2)) = ((m - 1) * (3 * S - 2)) * (S * (3 * S - 8)) := by ac_rfl
      have hc2 : (m - 1) * (3 * S - 8) * (3 * m) = 3 * m * ((m - 1) * (3 * S - 8)) := by ac_rfl
      rw [hc1, hc2]
    rw [p1, p2]
    have hrhs : 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m =
        6 * (S * S) - 21 * (m * S) + 18 * (m * m) - 7 * S + 8 * m := by
      have hn : n = S - m := by omega
      have hnn : n * n = S * S - 2 * (m * S) + m * m := by
        rw [hn, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S m]; omega
      have hmn : m * n = m * S - m * m := by rw [hn, Int.mul_sub]
      rw [hnn, hmn, hn]; omega
    rw [hrhs]
    have e1 : (m - 1) * (3 * S - 2) * (3 * S - 8) =
        9 * (m * (S * S)) - 30 * (m * S) + 16 * m - 9 * (S * S) + 30 * S - 16 := by
      have q : (3 * S - 2) * (3 * S - 8) = 9 * (S * S) - 30 * S + 16 := by
        have h9 : 3 * S * (3 * S) = 9 * (S * S) := by
          have : (3 : Int) * 3 = 9 := rfl; rw [← this]; ac_rfl
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h9]; omega
      have c1 : m * (9 * (S * S)) = 9 * (m * (S * S)) := by ac_rfl
      have c2 : m * (30 * S) = 30 * (m * S) := by ac_rfl
      rw [Int.mul_assoc (m - 1), q, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, c1, c2]; omega
    have e2 : (6 * m - 2) * ((S - 2) * (3 * S - 8)) =
        18 * (m * (S * S)) - 84 * (m * S) + 96 * m - 6 * (S * S) + 28 * S - 32 := by
      have q : (S - 2) * (3 * S - 8) = 3 * (S * S) - 14 * S + 16 := by
        have h3s : S * (3 * S) = 3 * (S * S) := by ac_rfl
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h3s]; omega
      have c1 : 6 * m * (3 * (S * S)) = 18 * (m * (S * S)) := by
        have : (6 : Int) * 3 = 18 := rfl; rw [← this]; ac_rfl
      have c2 : 6 * m * (14 * S) = 84 * (m * S) := by
        have : (6 : Int) * 14 = 84 := rfl; rw [← this]; ac_rfl
      have c3 : 2 * (3 * (S * S)) = 6 * (S * S) := by
        have : (2 : Int) * 3 = 6 := rfl; rw [← this]; ac_rfl
      have c4 : 2 * (14 * S) = 28 * S := by
        have : (2 : Int) * 14 = 28 := rfl; rw [← this]; ac_rfl
      rw [q, Int.sub_mul, Int.mul_add (6 * m), Int.mul_sub (6 * m), Int.mul_add 2, Int.mul_sub 2, c1, c2, c3, c4]; omega
    have e3 : 3 * (m - 2) * ((m - 1) * (3 * S - 2)) =
        9 * (m * m * S) - 27 * (m * S) + 18 * S - 6 * (m * m) + 18 * m - 12 := by
      have q : 3 * (m - 2) * (m - 1) = 3 * (m * m) - 9 * m + 6 := by
        have q0 : (m - 2) * (m - 1) = m * m - 3 * m + 2 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
        rw [Int.mul_assoc 3, q0, Int.mul_add 3, Int.mul_sub 3]; omega
      have c1 : 3 * (m * m) * (3 * S) = 9 * (m * m * S) := by
        have : (3 : Int) * 3 = 9 := rfl; rw [← this]; ac_rfl
      have c2 : 9 * m * (3 * S) = 27 * (m * S) := by
        have : (9 : Int) * 3 = 27 := rfl; rw [← this]; ac_rfl
      rw [← Int.mul_assoc (3 * (m - 2)), q, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, c1, c2]; omega
    have e4 : 3 * m * ((m - 1) * (3 * S - 8)) =
        9 * (m * m * S) - 9 * (m * S) - 24 * (m * m) + 24 * m := by
      have q : 3 * m * (m - 1) = 3 * (m * m) - 3 * m := by
        rw [Int.mul_assoc 3, Int.mul_sub, Int.mul_one]; omega
      have c1 : 3 * (m * m) * (3 * S) = 9 * (m * m * S) := by
        have : (3 : Int) * 3 = 9 := rfl; rw [← this]; ac_rfl
      have c2 : 3 * m * (3 * S) = 9 * (m * S) := by
        have : (3 : Int) * 3 = 9 := rfl; rw [← this]; ac_rfl
      rw [← Int.mul_assoc (3 * m), q, Int.mul_sub, Int.sub_mul, Int.sub_mul, c1, c2]; omega
    have e5 : (6 * m - 2) * (3 * (m - 2)) = 18 * (m * m) - 42 * m + 12 := by
      have c1 : 6 * m * (3 * m) = 18 * (m * m) := by
        have : (6 : Int) * 3 = 18 := rfl; rw [← this]; ac_rfl
      rw [Int.mul_sub 3, Int.sub_mul, Int.mul_sub, Int.mul_sub, c1]; omega
    rw [e1, e2, e3, e4, e5]; omega
  rw [hinner]; ac_rfl
