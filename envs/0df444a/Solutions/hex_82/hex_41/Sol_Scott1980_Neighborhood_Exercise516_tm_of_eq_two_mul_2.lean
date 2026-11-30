-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:51:12.784138+00:00
-- url     : https://prove2.me/submissions/c6578152-49d6-49e1-a6f9-dbd7958cfda1

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
import Theorems.hex_23.hex_c5.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution {x y : ℕ} (h : x = 2 * y) : tm x = tm y := by
  rw [h, tm_two_mul]
end Scott1980.Neighborhood.Exercise516
