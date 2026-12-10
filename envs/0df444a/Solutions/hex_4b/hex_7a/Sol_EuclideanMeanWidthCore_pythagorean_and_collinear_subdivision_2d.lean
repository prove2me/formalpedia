-- Prove2me | solution 1 for EuclideanMeanWidthCore.pythagorean_and_collinear_subdivision_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:56:27.455173+00:00
-- url     : https://prove2.me/submissions/d01dd24c-ab79-472e-9d10-381ba010169b

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution
    (m n ax ay bx by_ p q : Int) :
    ((m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) = (m * m + n * n) * (m * m + n * n)) ∧
    (let qx := (q - p) * ax + p * bx
     let qy := (q - p) * ay + p * by_
     let dAB := (bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay)
     ((qx - q * ax) * (qx - q * ax) + (qy - q * ay) * (qy - q * ay) = (p * p) * dAB) ∧
     ((q * bx - qx) * (q * bx - qx) + (q * by_ - qy) * (q * by_ - qy) = ((q - p) * (q - p)) * dAB) ∧
     (p + (q - p) = q)) := by
  refine ⟨by grind, ?_⟩
  dsimp only
  refine ⟨by grind, by grind, by omega⟩
