-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBranchInt_differentiable_hypIncl_e5496dda0ed7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:11.5037+00:00
-- url     : https://prove2.me/submissions/f1bc4bc2-2ab3-4d77-b369-bf452ea5b6b2

import Mathlib
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_9a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBranchInt
open ReciprocityTheory.AnForm.A (hypIncl)
namespace GroundTheory.Heights₂.Heights.SliceBranchInt
theorem _root_.solution {d : ℕ} : Differentiable ℂ (hypIncl : (Fin d → ℂ) → Fin (d + 1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [hypIncl, Fin.cons_zero]
    exact differentiable_const _
  · simp only [hypIncl, Fin.cons_succ]
    exact differentiable_apply j
end GroundTheory.Heights₂.Heights.SliceBranchInt
