-- Prove2me | solution 1 for HodgeBraessCore.surgery_determinant_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:56:07.248086+00:00
-- url     : https://prove2.me/submissions/c84cdf07-ba59-4150-9787-91ad54ba79a8

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (a u alpha : Int) :
    surgeryMatrix11 a u * surgeryMatrix22 alpha -
    surgeryMatrix12 alpha u * surgeryMatrix12 alpha u = alpha * alpha * a := by
  dsimp only [surgeryMatrix11, surgeryMatrix12, surgeryMatrix22]
  rw [Int.add_mul]
  have h1 : a * (alpha * alpha) = alpha * alpha * a := Int.mul_comm _ _
  have h2 : u * u * (alpha * alpha) = alpha * u * (alpha * u) := by
    calc u * u * (alpha * alpha)
        = u * (u * (alpha * alpha)) := by rw [Int.mul_assoc]
      _ = u * (alpha * alpha * u) := by rw [Int.mul_comm u (alpha * alpha)]
      _ = u * (alpha * (alpha * u)) := by rw [Int.mul_assoc alpha alpha u]
      _ = (u * alpha) * (alpha * u) := by rw [← Int.mul_assoc]
      _ = (alpha * u) * (alpha * u) := by rw [Int.mul_comm u alpha]
  rw [h1, h2]; omega
