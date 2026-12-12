-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.fuss_n6_bicentric_hexagon_exact_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:18:45.417331+00:00
-- url     : https://prove2.me/submissions/f91fdac2-7765-4f3f-b794-58a28a9bfb39

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
import Theorems.hex_a2.hex_db.Thm_ApollonianDescartesCaseyGeometry_sq_eq_zero_int
import Theorems.hex_12.hex_45.Thm_ApollonianDescartesCaseyGeometry_sq_nonneg_int

open ApollonianDescartesCaseyGeometry

theorem solution (R r d u v : Int) :
    let F6 := fun RR rr dd : Int =>
      3 * (RR ^ 2 - dd ^ 2) ^ 4 - 4 * rr ^ 2 * (RR ^ 2 + dd ^ 2) * (RR ^ 2 - dd ^ 2) ^ 2
        - 16 * rr ^ 4 * dd ^ 2 * RR ^ 2;
    let t := R ^ 2 - d ^ 2;
    4 * F6 R r d + 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) ∧
    F6 (u + v) (2 * u * v) (u - v) = 256 * u ^ 4 * v ^ 4 * (3 - 2 * (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) ^ 2) ∧
    (F6 R r d = 0 → 0 ≤ d → d < R → 4 * r ^ 2 ≤ 3 * R ^ 2 ∧ (4 * r ^ 2 = 3 * R ^ 2 ↔ d = 0)) := by
  dsimp only
  have hid1 : 4 * (3 * (R ^ 2 - d ^ 2) ^ 4 - 4 * r ^ 2 * (R ^ 2 + d ^ 2) * (R ^ 2 - d ^ 2) ^ 2
          - 16 * r ^ 4 * d ^ 2 * R ^ 2)
        + 12 * d ^ 2 * (6 * (R ^ 2 - d ^ 2) ^ 3 + 11 * (R ^ 2 - d ^ 2) ^ 2 * d ^ 2
          + 9 * (R ^ 2 - d ^ 2) * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * (R ^ 2 - d ^ 2) ^ 2
          + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) := by grind
  have hid2 : 3 * ((u + v) ^ 2 - (u - v) ^ 2) ^ 4
        - 4 * (2 * u * v) ^ 2 * ((u + v) ^ 2 + (u - v) ^ 2) * ((u + v) ^ 2 - (u - v) ^ 2) ^ 2
        - 16 * (2 * u * v) ^ 4 * (u - v) ^ 2 * (u + v) ^ 2
      = 256 * u ^ 4 * v ^ 4 * (3 - 2 * (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) ^ 2) := by grind
  refine ⟨hid1, hid2, ?_⟩
  intro hf6 hd0 hdlt
  rw [hf6] at hid1
  let t := R ^ 2 - d ^ 2
  have hR_pos : 0 < R := by omega
  have hR2 : 0 < R ^ 2 := by
    have hsq : R ^ 2 = R * R := by grind
    rw [hsq]; exact Int.mul_pos hR_pos hR_pos
  have hd2_nn := sq_nonneg_int d
  have hr2_nn := sq_nonneg_int r
  have ht_pos : 0 < t := by
    have hf : t = (R - d) * (R + d) := by grind
    rw [hf]; exact Int.mul_pos (by omega) (by omega)
  have ht2_pos : 0 < t ^ 2 := by
    have hsq : t ^ 2 = t * t := by grind
    rw [hsq]; exact Int.mul_pos ht_pos ht_pos
  have ht3_pos : 0 < t ^ 3 := by
    have hc : t ^ 3 = t ^ 2 * t := by grind
    rw [hc]; exact Int.mul_pos ht2_pos ht_pos
  have hd4_nn : 0 ≤ d ^ 4 := by
    have hq : d ^ 4 = (d ^ 2) ^ 2 := by grind
    rw [hq]; exact sq_nonneg_int _
  have hd6_nn : 0 ≤ d ^ 6 := by
    have h6 : d ^ 6 = (d ^ 3) ^ 2 := by grind
    rw [h6]; exact sq_nonneg_int _
  have htail_inner_pos : 0 < 6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6 := by
    have p1 : 0 ≤ t ^ 2 * d ^ 2 := Int.mul_nonneg (by omega) hd2_nn
    have p2 : 0 ≤ t * d ^ 4 := Int.mul_nonneg (by omega) hd4_nn
    have a1 : 11 * t ^ 2 * d ^ 2 = 11 * (t ^ 2 * d ^ 2) := by grind
    have a2 : 9 * t * d ^ 4 = 9 * (t * d ^ 4) := by grind
    omega
  have htail_nn : 0 ≤ 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6) :=
    Int.mul_nonneg (by omega) (by omega)
  have hcoeff_pos : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) := by
    have c1 : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 := Int.mul_pos (by omega) ht2_pos
    have c2 : 0 ≤ 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  have hid1t : 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) := by
    dsimp only [t]; omega
  have hle : 4 * r ^ 2 ≤ 3 * R ^ 2 := by
    by_cases h : 4 * r ^ 2 ≤ 3 * R ^ 2
    · exact h
    · have hp := Int.mul_pos (by omega : 0 < -(3 * R ^ 2 - 4 * r ^ 2)) hcoeff_pos
      have hf : -(3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2))
          = -((3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2))) := by grind
      omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hz : 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6) = 0 := by
      have h0 : 3 * R ^ 2 - 4 * r ^ 2 = 0 := by omega
      rw [h0] at hid1t; grind
    rcases Int.mul_eq_zero.mp hz with h0 | h1
    · exact sq_eq_zero_int (by omega)
    · omega
  · intro hd0'
    have hcoeff0 : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) := hcoeff_pos
    have hzero : (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) = 0 := by
      rw [← hid1t, hd0']; grind
    rcases Int.mul_eq_zero.mp hzero with h0 | h1
    · omega
    · omega
