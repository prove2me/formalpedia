-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:35.778414+00:00
-- url     : https://prove2.me/submissions/d5388ae1-a15f-4d78-ac0c-629ba215e77e

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_25.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_anchor_cdf6529f9589
import Theorems.hex_2d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990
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
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution : ContDiff ℝ ∞ (ins jj) := by
  refine contDiff_pi.2 fun p => ?_
  obtain ⟨k, j⟩ := p
  by_cases h : j = jj k
  · subst h
    simp only [ins_anchor]
    exact contDiff_const
  · simp only [ins_ne jj _ h]
    exact contDiff_apply ℝ ℂ _
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
