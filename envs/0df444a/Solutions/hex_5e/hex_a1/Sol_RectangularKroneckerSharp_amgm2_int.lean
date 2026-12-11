-- Prove2me | solution 1 for RectangularKroneckerSharp.amgm2_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:57:07.489172+00:00
-- url     : https://prove2.me/submissions/0eded35a-9617-412c-b718-e8928d79871d

import Theorems.hex_1d.hex_d7.Thm_RectangularKroneckerSharp_sq_add_int
import Theorems.hex_23.hex_80.Thm_RectangularKroneckerSharp_sq_nonneg_int
import Theorems.hex_4e.hex_cd.Thm_RectangularKroneckerSharp_sq_sub_int

open RectangularKroneckerSharp

theorem solution (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have h1 := sq_add_int x y
  have h2 := sq_sub_int x y
  have h3 := sq_nonneg_int (x - y)
  omega
