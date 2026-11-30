-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:51:54.723594+00:00
-- url     : https://prove2.me/submissions/9ff0d379-cf14-4c7e-820e-028aaf00b34c

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
import Theorems.hex_4e.hex_61.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul_add_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution {x y : ℕ} (h : x = 2 * y + 1) : tm x = !tm y := by
  rw [h, tm_two_mul_add_one]
end Scott1980.Neighborhood.Exercise516
