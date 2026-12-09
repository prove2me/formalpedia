-- Prove2me | solution 1 for FrontierF133.quad4_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:27:01.81756+00:00
-- url     : https://prove2.me/submissions/0f6b835f-a741-47c2-a21e-f53ebd480f02

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (a b : Int) :
    (4 * b - a) * (4 * b - a) - 4 * (4 * b - a) * b + b * b = b * b - 4 * b * a + a * a := by
  have h1 : (4 * b - a) * (4 * b - a) - 4 * (4 * b - a) * b =
      (4 * b - a) * (4 * b - a) - (4 * b - a) * (4 * b) := by
    have ha : 4 * (4 * b - a) * b = (4 * b - a) * (4 * b) := by
      rw [Int.mul_comm 4 (4 * b - a), Int.mul_assoc (4 * b - a) 4 b]
    rw [ha]
  have h2 : (4 * b - a) * (4 * b - a) - (4 * b - a) * (4 * b) =
      (4 * b - a) * ((4 * b - a) - 4 * b) := (Int.mul_sub (4 * b - a) (4 * b - a) (4 * b)).symm
  have h3 : (4 * b - a) - 4 * b = -a := by omega
  have h4 : (4 * b - a) * (-a) = -(4 * b * a - a * a) := by
    rw [Int.mul_neg, Int.sub_mul]
  have h5 : 4 * b * a = 4 * a * b := by
    rw [Int.mul_assoc 4 b a, Int.mul_comm b a, ← Int.mul_assoc 4 a b]
  rw [h1, h2, h3, h4]
  omega
