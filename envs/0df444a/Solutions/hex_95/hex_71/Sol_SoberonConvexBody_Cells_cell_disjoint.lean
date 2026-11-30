-- Prove2me | solution 1 for SoberonConvexBody.Cells.cell_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:15.520115+00:00
-- url     : https://prove2.me/submissions/ca4aef9f-1e94-4a1d-9a70-27789ba2b0af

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
theorem _root_.solution {c : HyperplaneCfg} {s t : Walsh4.Pattern} (hst : s ≠ t) :
    Disjoint (cell c s) (cell c t) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  exact hst (hxs.symm.trans hxt)
end SoberonConvexBody.Cells
