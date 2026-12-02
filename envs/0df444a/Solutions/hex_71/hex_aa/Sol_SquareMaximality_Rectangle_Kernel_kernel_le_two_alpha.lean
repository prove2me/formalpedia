-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_le_two_alpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:59:28.830899+00:00
-- url     : https://prove2.me/submissions/9e59ac00-eb3a-4ca0-a878-676d45887866

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Theorems.hex_a4.hex_93.Thm_SquareMaximality_Rectangle_Kernel_kernel_one
import Theorems.hex_33.hex_c9.Thm_SquareMaximality_Rectangle_Kernel_kernel_monotoneOn

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    kernel x ≤ 2 * alpha := by
  rw [← kernel_one]
  exact kernel_monotoneOn ⟨hx0, hx1⟩ (by constructor <;> norm_num) hx1
end SquareMaximality.Rectangle.Kernel
