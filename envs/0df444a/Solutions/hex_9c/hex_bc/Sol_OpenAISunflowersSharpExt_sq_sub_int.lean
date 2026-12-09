-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sq_sub_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:01:48.246976+00:00
-- url     : https://prove2.me/submissions/a3d1bdbf-d3e5-48f7-8c26-cd21f3a749f1

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
