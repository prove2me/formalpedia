-- Prove2me | solution 1 for SoberonConvexBody.Cells.sum_cellMass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:37.477727+00:00
-- url     : https://prove2.me/submissions/d626266b-baeb-4dbb-810e-fc2cbe773576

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
    (mu : Measure E4) [IsFiniteMeasure mu] (c : HyperplaneCfg) :
    (∑ s : Walsh4.Pattern, cellMass mu c s) = mu.real Set.univ := by
  classical
  let F : Walsh4.Pattern -> E4 -> Real := fun s =>
    (cell c s).indicator (fun _ => 1)
  have hF (s : Walsh4.Pattern) : Integrable (F s) mu :=
    (integrable_const (1 : Real)).indicator (measurableSet_cell c s)
  have hpartition : (fun x => ∑ s : Walsh4.Pattern, F s x) = fun _ => 1 := by
    funext x
    calc
      (∑ s : Walsh4.Pattern, F s x) = F (pattern c x) x := by
        apply Finset.sum_eq_single
        · intro s _ hs
          simp [F, cell, Ne.symm hs]
        · simp
      _ = 1 := by simp [F, cell]
  calc
    (∑ s : Walsh4.Pattern, cellMass mu c s) =
        ∑ s : Walsh4.Pattern, ∫ x, F s x ∂ mu := by
      apply Finset.sum_congr rfl
      intro s _
      simp [F, integral_indicator (measurableSet_cell c s), cellMass]
    _ = ∫ x, (∑ s : Walsh4.Pattern, F s x) ∂ mu :=
      (integral_finsetSum Finset.univ (fun s _ => hF s)).symm
    _ = ∫ _x : E4, (1 : Real) ∂ mu := by rw [hpartition]
    _ = mu.real Set.univ := by simp
end SoberonConvexBody.Cells
