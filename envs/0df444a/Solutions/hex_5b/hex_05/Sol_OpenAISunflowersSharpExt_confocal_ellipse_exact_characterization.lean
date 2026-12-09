-- Prove2me | solution 1 for OpenAISunflowersSharpExt.confocal_ellipse_exact_characterization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:02:39.255342+00:00
-- url     : https://prove2.me/submissions/91ed5011-26f6-45dd-bc5b-7904e258cdeb

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_c5.hex_bc.Thm_OpenAISunflowersSharpExt_mul_sq_eq
import Theorems.hex_42.hex_6d.Thm_OpenAISunflowersSharpExt_sq_add_int
import Theorems.hex_9c.hex_bc.Thm_OpenAISunflowersSharpExt_sq_sub_int

open OpenAISunflowersSharpExt

theorem solution
    (s y D r1 r2 a : Int)
    (hr1 : r1 * r1 = s * s + y * y)
    (hr2 : r2 * r2 = s * s + (D - y) * (D - y))
    (hsum : r1 + r2 = a) :
    (a * a) * (4 * (s * s)) + (a * a - D * D) * ((2 * y - D) * (2 * y - D))
    = (a * a) * (a * a - D * D) := by
  have hdiff_sq : r1 * r1 - r2 * r2 = D * (2 * y - D) := by
    rw [hr1, hr2, sq_sub_int D y, Int.mul_sub D (2 * y) D]
    have hm : D * (2 * y) = 2 * (D * y) := by ac_rfl
    rw [hm]; omega
  have ha_diff : a * (r1 - r2) = D * (2 * y - D) := by
    have hfac : (r1 + r2) * (r1 - r2) = r1 * r1 - r2 * r2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm r2 r1]; omega
    rw [← hsum, hfac, hdiff_sq]
  have h2ar1 : 2 * a * r1 = a * a + D * (2 * y - D) := by
    have h1 : a * (r1 + r2) + a * (r1 - r2) = 2 * a * r1 := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_assoc 2 a r1]; omega
    rw [← h1, hsum, ha_diff]
  have hsq_eq : (2 * a * r1) * (2 * a * r1) = (a * a + D * (2 * y - D)) * (a * a + D * (2 * y - D)) := by
    rw [h2ar1]
  have hlhs : (2 * a * r1) * (2 * a * r1) = (a * a) * (4 * (s * s)) + (a * a) * (4 * (y * y)) := by
    rw [mul_sq_eq (2 * a) r1, mul_sq_eq 2 a, hr1, Int.mul_add]
    have a1 : (2 : Int) * 2 * (a * a) * (s * s) = (a * a) * (4 * (s * s)) := by ac_rfl
    have a2 : (2 : Int) * 2 * (a * a) * (y * y) = (a * a) * (4 * (y * y)) := by ac_rfl
    rw [a1, a2]
  have hrhs : (a * a + D * (2 * y - D)) * (a * a + D * (2 * y - D))
      = (a * a) * (a * a) + 2 * ((a * a) * (D * (2 * y - D))) + (D * D) * ((2 * y - D) * (2 * y - D)) := by
    rw [sq_add_int (a * a) (D * (2 * y - D)), mul_sq_eq D (2 * y - D)]
  have h4y : 4 * (y * y) = (2 * y - D) * (2 * y - D) + 2 * (D * (2 * y - D)) + D * D := by
    rw [sq_sub_int (2 * y) D, mul_sq_eq 2 y, Int.mul_sub D (2 * y) D]
    have t1 : (2 : Int) * 2 * (y * y) = 4 * (y * y) := by ac_rfl
    have t2 : 2 * (2 * y * D) = 2 * (D * (2 * y)) := by ac_rfl
    rw [t1, t2]; omega
  rw [hlhs, hrhs] at hsq_eq
  rw [h4y, Int.mul_add (a * a), Int.mul_add (a * a)] at hsq_eq
  have hdist1 : (a * a - D * D) * ((2 * y - D) * (2 * y - D))
      = (a * a) * ((2 * y - D) * (2 * y - D)) - (D * D) * ((2 * y - D) * (2 * y - D)) :=
    Int.sub_mul _ _ _
  have hdist2 : (a * a) * (a * a - D * D) = (a * a) * (a * a) - (a * a) * (D * D) :=
    Int.mul_sub _ _ _
  have h2a : (a * a) * (2 * (D * (2 * y - D))) = 2 * ((a * a) * (D * (2 * y - D))) := by ac_rfl
  rw [hdist1, hdist2]
  rw [h2a] at hsq_eq
  omega
