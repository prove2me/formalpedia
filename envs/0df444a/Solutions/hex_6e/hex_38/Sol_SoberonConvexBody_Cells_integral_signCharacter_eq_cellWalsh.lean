-- Prove2me | solution 1 for SoberonConvexBody.Cells.integral_signCharacter_eq_cellWalsh
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:16.134262+00:00
-- url     : https://prove2.me/submissions/b618b0ee-7e44-4702-9896-91e388a6c865

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Theorems.hex_ff.hex_7e.Thm_SoberonConvexBody_Cells_measurableSet_cell
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody.Cells
theorem _root_.solution
    (μ : Measure E4) [IsFiniteMeasure μ] (c : HyperplaneCfg) (I : Walsh4.Index) :
    (∫ x, signCharacter c I x ∂μ) = cellWalsh μ c I := by
  classical
  let F : Walsh4.Pattern → E4 → ℝ := fun s =>
    (cell c s).indicator (fun _ => Walsh4.char I s)
  have hpoint : (fun x => signCharacter c I x) = fun x => ∑ s, F s x := by
    funext x
    rw [Finset.sum_eq_single (pattern c x)]
    · simp [F, signCharacter, cell]
    · intro s _ hne
      simp [F, cell, hne.symm]
    · simp
  rw [hpoint]
  rw [MeasureTheory.integral_finsetSum]
  · simp only [F, MeasureTheory.integral_indicator (measurableSet_cell c _)]
    simp [cellWalsh, Walsh4.transform, cellMass, mul_comm]
  · intro s _
    exact (integrable_const (Walsh4.char I s)).indicator (measurableSet_cell c s)
end SoberonConvexBody.Cells
