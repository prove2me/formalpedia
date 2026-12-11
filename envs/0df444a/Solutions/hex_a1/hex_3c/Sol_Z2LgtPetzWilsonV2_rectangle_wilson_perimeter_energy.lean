-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:23:09.113306+00:00
-- url     : https://prove2.me/submissions/05d9b253-d189-4b47-9608-5dfbbbadd004

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (R T : Int) (gh gv : Int) :
    (2 * R) * (2 * gh) + (2 * T) * (2 * gv) = 4 * R * gh + 4 * T * gv := by
  have h1 : (2 * R) * (2 * gh) = 4 * R * gh := by
    calc (2 * R) * (2 * gh) = 2 * (R * (2 * gh)) := Int.mul_assoc 2 R (2 * gh)
    _ = 2 * (2 * (R * gh)) := by
      have : R * (2 * gh) = 2 * (R * gh) := by
        calc R * (2 * gh) = (R * 2) * gh := (Int.mul_assoc R 2 gh).symm
        _ = (2 * R) * gh := by rw [Int.mul_comm R 2]
        _ = 2 * (R * gh) := Int.mul_assoc 2 R gh
      rw [this]
    _ = (2 * 2) * (R * gh) := (Int.mul_assoc 2 2 (R * gh)).symm
    _ = 4 * (R * gh) := rfl
    _ = 4 * R * gh := (Int.mul_assoc 4 R gh).symm
  have h2 : (2 * T) * (2 * gv) = 4 * T * gv := by
    calc (2 * T) * (2 * gv) = 2 * (T * (2 * gv)) := Int.mul_assoc 2 T (2 * gv)
    _ = 2 * (2 * (T * gv)) := by
      have : T * (2 * gv) = 2 * (T * gv) := by
        calc T * (2 * gv) = (T * 2) * gv := (Int.mul_assoc T 2 gv).symm
        _ = (2 * T) * gv := by rw [Int.mul_comm T 2]
        _ = 2 * (T * gv) := Int.mul_assoc 2 T gv
      rw [this]
    _ = (2 * 2) * (T * gv) := (Int.mul_assoc 2 2 (T * gv)).symm
    _ = 4 * (T * gv) := rfl
    _ = 4 * T * gv := (Int.mul_assoc 4 T gv).symm
  rw [h1, h2]
