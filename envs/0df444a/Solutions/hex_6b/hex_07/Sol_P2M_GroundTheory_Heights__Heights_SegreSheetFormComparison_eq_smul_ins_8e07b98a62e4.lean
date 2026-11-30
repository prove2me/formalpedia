-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:05:40.411132+00:00
-- url     : https://prove2.me/submissions/109f8fc0-0f26-4741-804c-d734af638706

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_25.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_anchor_cdf6529f9589
import Theorems.hex_2d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990
import Theorems.hex_f4.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pt_eS_c392d36125f6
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
theorem _root_.solution (w : (Σ k, ι k) → ℂ) (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    w = fun p => w ⟨p.1, jj p.1⟩ * ins jj (nrm jj w) p := by
  funext ⟨k, j⟩
  by_cases h : j = jj k
  · subst h
    simp [ins_anchor]
  · rw [ins_ne jj _ h]
    simp only [nrm]
    rw [pt_eS jj h]
    dsimp only
    rw [mul_div_cancel₀ _ (hw k)]
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
