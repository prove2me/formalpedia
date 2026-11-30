-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.holdsOff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:46.547305+00:00
-- url     : https://prove2.me/submissions/562dd620-3abf-4b83-a95d-97660681f205

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Theorems.hex_63.hex_a5.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_mono
import Theorems.hex_68.hex_2b.Thm_PositivityTheory_Xgp_c_bm_exists_local_holdsOff_of_forall
import Theorems.hex_03.hex_ae.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_and
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Q₀ : Ideal (MRing J)}
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution (hQ : Q₀.IsPrime) {α : Type} [Finite α] {G : α → Ideal (MRing J) → Prop}
    (h : ∀ a, HoldsOff Q₀ (G a)) : HoldsOff Q₀ fun Q => ∀ a, G a Q := by
  classical
  haveI := Fintype.ofFinite α
  have key : ∀ s : Finset α, HoldsOff Q₀ fun Q => ∀ a ∈ s, G a Q := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact holdsOff_of_forall hQ (by simp)
    | insert a s _ ih =>
      refine (HoldsOff.and hQ (h a) ih).mono fun Q hh b hb => ?_
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hh.1
      · exact hh.2 b hb
  exact (key Finset.univ).mono fun Q hh a => hh a (Finset.mem_univ a)
end PositivityTheory.Xgp.c_bm_exists_local
