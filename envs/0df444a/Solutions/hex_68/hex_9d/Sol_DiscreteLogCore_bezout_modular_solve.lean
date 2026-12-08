-- Prove2me | solution 1 for DiscreteLogCore.bezout_modular_solve
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:13:50.443766+00:00
-- url     : https://prove2.me/submissions/4b1243c8-f7f1-4ba3-84f6-af0ad9f064f3

import Definitions.hex_47.hex_08.Def_DiscreteLogCore_9V5R3K

open DiscreteLogCore

theorem solution (a m u v b : Int) (hbez : u * a + v * m = 1) :
    (a * (u * b)) % m = b % m := by
  have hrew : a * (u * b) = b + m * (-(v * b)) := by
    have h1 : a * (u * b) = (u * a) * b := by
      calc a * (u * b) = (a * u) * b := (Int.mul_assoc a u b).symm
        _ = (u * a) * b := by rw [Int.mul_comm a u]
    have h2 : u * a = 1 - v * m := by omega
    rw [h1, h2, Int.sub_mul, Int.one_mul, Int.mul_neg]
    have h3 : (v * m) * b = m * (v * b) := by
      calc (v * m) * b = (m * v) * b := by rw [Int.mul_comm v m]
        _ = m * (v * b) := Int.mul_assoc m v b
    rw [h3]; omega
  rw [hrew, Int.add_mul_emod_self_left]
