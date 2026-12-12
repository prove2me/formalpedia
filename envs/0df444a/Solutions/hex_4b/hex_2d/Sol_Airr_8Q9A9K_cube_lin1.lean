-- Prove2me | solution 1 for Airr_8Q9A9K.cube_lin1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:22:50.80082+00:00
-- url     : https://prove2.me/submissions/d447a1bd-79e3-4a60-9550-fa91564a93df

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_47.hex_72.Thm_Airr_8Q9A9K_sq_lin1

open Airr_8Q9A9K

theorem solution (a b u : Int) :
    (a + b * u) ^ 3 =
    a * a * a + (3 * a * a * b) * u + (3 * a * b * b) * (u * u) + (b * b * b) * (u * u * u) := by
  rw [Int.pow_succ, sq_lin1 a b u]
  rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : (2 * a * b) * u * a = (2 * a * a * b) * u := by
    rw [Int.mul_comm ((2 * a * b) * u) a]
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc 2 a a]
  have h2 : a * a * (b * u) = (a * a * b) * u := by rw [← Int.mul_assoc]
  have h3 : b * b * (u * u) * a = (a * b * b) * (u * u) := by
    rw [Int.mul_comm (b * b * (u * u)) a, ← Int.mul_assoc a (b * b) (u * u), ← Int.mul_assoc a b b]
  have h4 : (2 * a * b) * u * (b * u) = (2 * a * b * b) * (u * u) := by
    rw [Int.mul_assoc, ← Int.mul_assoc u b u, Int.mul_comm u b, Int.mul_assoc b u u, ← Int.mul_assoc]
  have h5 : b * b * (u * u) * (b * u) = (b * b * b) * (u * u * u) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (u * u) b u, Int.mul_comm (u * u) b, Int.mul_assoc b (u * u) u, ← Int.mul_assoc]
  have h12 : (2 * a * a * b) * u + (a * a * b) * u = (3 * a * a * b) * u := by
    rw [← Int.add_mul]
    have : 2 * a * a * b + a * a * b = 3 * a * a * b := by
      have : 2 * a + a = 3 * a := by omega
      calc 2 * a * a * b + a * a * b
          = (2 * a * a + a * a) * b := (Int.add_mul _ _ _).symm
        _ = ((2 * a + a) * a) * b := by rw [← Int.add_mul]
        _ = 3 * a * a * b := by rw [this]
    rw [this]
  have h34 : (a * b * b) * (u * u) + (2 * a * b * b) * (u * u) = (3 * a * b * b) * (u * u) := by
    rw [← Int.add_mul]
    have : a * b * b + 2 * a * b * b = 3 * a * b * b := by
      have : a + 2 * a = 3 * a := by omega
      calc a * b * b + 2 * a * b * b
          = (a * b + 2 * a * b) * b := (Int.add_mul _ _ _).symm
        _ = ((a + 2 * a) * b) * b := by rw [← Int.add_mul]
        _ = 3 * a * b * b := by rw [this]
    rw [this]
  rw [h1, h2, h3, h4, h5]; omega
