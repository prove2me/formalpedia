-- Prove2me | solution 1 for RectangularKroneckerSharp.amgm3_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:57:41.35452+00:00
-- url     : https://prove2.me/submissions/5c79c184-1beb-439a-9fc5-f6e7f33168f6

import Theorems.hex_5e.hex_a1.Thm_RectangularKroneckerSharp_amgm2_int
import Theorems.hex_dd.hex_e0.Thm_RectangularKroneckerSharp_mul_scalar_pair
import Theorems.hex_23.hex_80.Thm_RectangularKroneckerSharp_sq_nonneg_int

open RectangularKroneckerSharp

theorem solution (a b c : Int) (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) :
    27 * (a * (b * c)) ≤ (a + b + c) * ((a + b + c) * (a + b + c)) := by
  let S : Int := a + b + c
  change 27 * (a * (b * c)) ≤ S * (S * S)
  by_cases hS : S = 0
  · have ha0 : a = 0 := by omega
    have hS0 : S = 0 := hS
    rw [hS0, ha0]
    simp only [Int.zero_mul, Int.mul_zero, Int.le_refl]
  · have hSpos : S > 0 := by omega
    have h1 : 4 * ((3 * a) * (3 * b)) ≤ (3 * a + 3 * b) * (3 * a + 3 * b) :=
      amgm2_int (3 * a) (3 * b)
    have h2 : 4 * ((3 * c) * S) ≤ (3 * c + S) * (3 * c + S) :=
      amgm2_int (3 * c) S
    have h3 : 4 * ((3 * a + 3 * b) * (3 * c + S)) ≤ (4 * S) * (4 * S) := by
      have hsum : (3 * a + 3 * b) + (3 * c + S) = 4 * S := by omega
      rw [← hsum]
      exact amgm2_int (3 * a + 3 * b) (3 * c + S)
    have hp2 : 4 * ((3 * c) * S) ≥ 0 :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hq1 : (3 * a + 3 * b) * (3 * a + 3 * b) ≥ 0 := sq_nonneg_int _
    have h12 : (4 * ((3 * a) * (3 * b))) * (4 * ((3 * c) * S)) ≤
        ((3 * a + 3 * b) * (3 * a + 3 * b)) * ((3 * c + S) * (3 * c + S)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 hp2) (Int.mul_le_mul_of_nonneg_left h2 hq1)
    have hsq3 : (4 * ((3 * a + 3 * b) * (3 * c + S))) * (4 * ((3 * a + 3 * b) * (3 * c + S))) ≤
        ((4 * S) * (4 * S)) * ((4 * S) * (4 * S)) := by
      have hn : 4 * ((3 * a + 3 * b) * (3 * c + S)) ≥ 0 :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have hn2 : (4 * S) * (4 * S) ≥ 0 := sq_nonneg_int _
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h3 hn) (Int.mul_le_mul_of_nonneg_left h3 hn2)
    have hrearr1 : (4 * ((3 * a) * (3 * b))) * (4 * ((3 * c) * S)) =
        16 * (27 * (a * (b * c)) * S) := by
      have p1 : 4 * ((3 * a) * (3 * b)) = 36 * (a * b) := by
        rw [mul_scalar_pair 3 3 a b, ← Int.mul_assoc 4 (3 * 3) (a * b)]; rfl
      have p2 : 4 * ((3 * c) * S) = 12 * (c * S) := by
        rw [Int.mul_assoc 3 c S, ← Int.mul_assoc 4 3 (c * S)]; rfl
      rw [p1, p2, mul_scalar_pair 36 12 (a * b) (c * S)]
      have e5 : (a * b) * (c * S) = (a * (b * c)) * S := by
        rw [Int.mul_assoc a b (c * S), ← Int.mul_assoc b c S, ← Int.mul_assoc a (b * c) S]
      have e6 : 16 * (27 * (a * (b * c)) * S) = (16 * 27) * ((a * (b * c)) * S) := by
        rw [Int.mul_assoc 27 (a * (b * c)) S, ← Int.mul_assoc 16 27]
      rw [e5, e6]; rfl
    have hrearr2 : (4 * ((3 * a + 3 * b) * (3 * c + S))) * (4 * ((3 * a + 3 * b) * (3 * c + S))) =
        16 * (((3 * a + 3 * b) * (3 * a + 3 * b)) * ((3 * c + S) * (3 * c + S))) := by
      let X : Int := 3 * a + 3 * b
      let Y : Int := 3 * c + S
      change (4 * (X * Y)) * (4 * (X * Y)) = 16 * ((X * X) * (Y * Y))
      rw [mul_scalar_pair 4 4 (X * Y) (X * Y), mul_scalar_pair X X Y Y]; rfl
    have hrearr3 : ((4 * S) * (4 * S)) * ((4 * S) * (4 * S)) =
        256 * ((S * (S * S)) * S) := by
      rw [mul_scalar_pair 4 4 S S, mul_scalar_pair (4 * 4) (4 * 4) (S * S) (S * S)]
      have eS4 : (S * S) * (S * S) = (S * (S * S)) * S := by
        rw [← Int.mul_assoc (S * S) S S, Int.mul_assoc S S S]
      rw [eS4]; rfl
    rw [hrearr1] at h12
    rw [hrearr2, hrearr3] at hsq3
    have hmul16 : 16 * (16 * (27 * (a * (b * c)) * S)) ≤ 256 * ((S * (S * S)) * S) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left h12 (by omega)) hsq3
    have h256 : 16 * (16 * (27 * (a * (b * c)) * S)) = 256 * (27 * (a * (b * c)) * S) := by
      rw [← Int.mul_assoc 16 16]; rfl
    rw [h256] at hmul16
    have hcancel256 : 27 * (a * (b * c)) * S ≤ (S * (S * S)) * S := by omega
    by_cases hfin : 27 * (a * (b * c)) ≤ S * (S * S)
    · exact hfin
    · have hgt : S * (S * S) < 27 * (a * (b * c)) := by omega
      have hgtS : (S * (S * S)) * S < (27 * (a * (b * c))) * S :=
        Int.mul_lt_mul_of_pos_right hgt hSpos
      omega
