-- Prove2me | solution 1 for SoberonConvexBody.Cells.mem_cell_pattern
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:31.449212+00:00
-- url     : https://prove2.me/submissions/4f07d471-2022-4729-a725-e33029f87d48

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody.Cells
theorem _root_.solution (c : HyperplaneCfg) (x : E4) :
    x ∈ cell c (pattern c x) := rfl
end SoberonConvexBody.Cells
