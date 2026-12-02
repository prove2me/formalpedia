-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:57:04.154045+00:00
-- url     : https://prove2.me/submissions/b8f1371b-9078-473e-a0f5-f05a322a8e73

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution : kernel 0 = 0 := by
  norm_num [kernel]
end SquareMaximality.Rectangle.Kernel
