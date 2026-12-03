-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_proof_864e016f3310
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:06:59.631868+00:00
-- url     : https://prove2.me/submissions/895a87de-08e0-415a-bb99-cb24f88b6d01

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_cc.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_finrank_map_mulRight_8202a1866498
import Theorems.hex_2b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_chartLatQ_eq_852e4be6b0bc
import Theorems.hex_6f.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856
import Theorems.hex_92.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_valueSpan_eq_96d5d56cbbd4
import Theorems.hex_1a.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_eventualValue_eq_3af4ffc91162
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_b1.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_proof_c08ea4c65cf4
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b4.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_X_mem_of_eq_zero_e9e44dbdbf54
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open SectionsDimZero
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SectionsDimZero
theorem _root_.solution : SectionsDimZero.Statement := by
  intro K _ ι _ Ω _ _ y a n hP
  classical
  choose c hcX using hP.2.1.2.2
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 => hcX k (CoordCurveDegree.X_mem_of_eq_zero h0)
  obtain ⟨D, hD⟩ := exists_le_span hP c hc
  rw [chartLatQ_eq hP c hc, finrank_map_mulRight _
    (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k))]
  symm
  unfold genDeg NumbersDVR.intNum
  simp only [NumbersDVR.mixedDiff, List.ofFn_zero, List.foldr_nil]
  apply eventualValue_eq
  filter_upwards [eventually_ge_atTop (fun _ : K => (D : ℤ))] with m hm
  have hm0 : ∀ k, (D : ℤ) ≤ m k := hm
  have e : m = fun k => (((m k).toNat : ℕ) : ℤ) := funext fun k => by
    have := hm0 k
    omega
  rw [e, HilbFnValueSpan.proof, valueSpan_eq y c hc D hD _ (fun k => by have := hm0 k; omega),
    finrank_map_mulRight _ (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k))]
end SectionsDimZero
end GroundTheory.Heights₂.Heights.HilbertSamuel
