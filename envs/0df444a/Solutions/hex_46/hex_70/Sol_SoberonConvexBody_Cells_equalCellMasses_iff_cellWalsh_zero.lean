-- Prove2me | solution 1 for SoberonConvexBody.Cells.equalCellMasses_iff_cellWalsh_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:24.52315+00:00
-- url     : https://prove2.me/submissions/e55c9e27-f3d8-43d6-900c-e0aed409e8c0

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Theorems.hex_6a.hex_ee.Thm_SoberonConvexBody_Cells_sum_cellMass
import Theorems.hex_e7.hex_f8.Thm_SoberonConvexBody_Walsh4_all_equal_iff_nontrivial_transform_zero


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody.Cells
theorem _root_.solution
    (μ : Measure E4) [IsFiniteMeasure μ] (c : HyperplaneCfg) :
    EqualCellMasses μ c ↔
      ∀ I : Walsh4.Index, I.Nonempty → cellWalsh μ c I = 0 := by
  unfold EqualCellMasses cellWalsh
  exact Walsh4.all_equal_iff_nontrivial_transform_zero
    (cellMass μ c) (μ.real Set.univ) (sum_cellMass μ c)
end SoberonConvexBody.Cells
