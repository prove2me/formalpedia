-- Prove2me | solution 1 for FD1D.abs_sub_le_one_of_mem_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:17.904646+00:00
-- url     : https://prove2.me/submissions/18e7635e-b727-4295-a5f5-63248db2e136

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
namespace FD1D
theorem _root_.solution {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x - y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
end FD1D
