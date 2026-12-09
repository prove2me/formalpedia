-- Prove2me | solution 1 for EuclideanGallaiCore.rot2_scale_distSq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:28:01.600185+00:00
-- url     : https://prove2.me/submissions/38426958-be75-47d3-ad56-5eec7e130c11

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem solution (a b tx ty x1 y1 x2 y2 : Int) :
    let u1 := a * x1 - b * y1 + tx
    let v1 := b * x1 + a * y1 + ty
    let u2 := a * x2 - b * y2 + tx
    let v2 := b * x2 + a * y2 + ty
    (u1 - u2) * (u1 - u2) + (v1 - v2) * (v1 - v2) =
      (a * a + b * b) * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) := by
  dsimp only
  let dx := x1 - x2
  let dy := y1 - y2
  have hdu : (a * x1 - b * y1 + tx) - (a * x2 - b * y2 + tx) = a * dx - b * dy := by
    dsimp only [dx, dy]; rw [Int.mul_sub, Int.mul_sub]; omega
  have hdv : (b * x1 + a * y1 + ty) - (b * x2 + a * y2 + ty) = b * dx + a * dy := by
    dsimp only [dx, dy]; rw [Int.mul_sub, Int.mul_sub]; omega
  rw [hdu, hdv]
  have sq_sub : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
    intro p q
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]; omega
  have sq_add : ∀ p q : Int, (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    intro p q
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]; omega
  have e1 := sq_sub (a * dx) (b * dy)
  have e2 := sq_add (b * dx) (a * dy)
  have hcross : (a * dx) * (b * dy) = (b * dx) * (a * dy) := by
    calc (a * dx) * (b * dy)
        = a * (dx * (b * dy)) := Int.mul_assoc _ _ _
      _ = a * (b * (dx * dy)) := by rw [← Int.mul_assoc dx b dy, Int.mul_comm dx b, Int.mul_assoc]
      _ = (a * b) * (dx * dy) := (Int.mul_assoc _ _ _).symm
      _ = (b * a) * (dx * dy) := by rw [Int.mul_comm a b]
      _ = b * (a * (dx * dy)) := Int.mul_assoc _ _ _
      _ = b * (dx * (a * dy)) := by rw [← Int.mul_assoc a dx dy, Int.mul_comm a dx, Int.mul_assoc]
      _ = (b * dx) * (a * dy) := (Int.mul_assoc _ _ _).symm
  have sq : ∀ p q : Int, (p * q) * (p * q) = (p * p) * (q * q) := by
    intro p q
    calc (p * q) * (p * q)
        = p * (q * (p * q)) := Int.mul_assoc _ _ _
      _ = p * (p * (q * q)) := by rw [← Int.mul_assoc q p q, Int.mul_comm q p, Int.mul_assoc]
      _ = (p * p) * (q * q) := (Int.mul_assoc _ _ _).symm
  rw [e1, e2, hcross, sq a dx, sq b dy, sq b dx, sq a dy]
  have hR : (a * a + b * b) * (dx * dx + dy * dy) =
      (a * a) * (dx * dx) + (a * a) * (dy * dy) + (b * b) * (dx * dx) + (b * b) * (dy * dy) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [hR]; omega
