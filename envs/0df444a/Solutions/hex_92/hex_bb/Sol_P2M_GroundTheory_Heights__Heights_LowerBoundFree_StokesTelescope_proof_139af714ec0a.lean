-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_proof_139af714ec0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:43:40.497295+00:00
-- url     : https://prove2.me/submissions/d18c0c32-3090-4f8e-8892-fe5cf99cf781

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Theorems.hex_ed.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_scale_552a0265081f
import Theorems.hex_a2.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_le_883bfa0b0041
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_51.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_a_d9ac1d35d747
import Theorems.hex_b1.hex_92.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_a_b735ba1ca580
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open StokesTelescope
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace StokesTelescope
theorem _root_.solution (hS : StokesStep.Statement) : StokesTelescope.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B p q t t' hII hq hMU hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ha : (X.MUq B p q t').a = (X.NbarQ B p q t).a := by
    simp only [ComponentSetting.MUq, MUc, ComponentSetting.NbarQ, smoothRepConj_a, smoothRep_a]
    rfl
  have h := top_sub_top_le hS (hII K ι) (n := D.n) D.arith hN hMU ha
  have hI0 : X.I0 B p q t t' = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ D.n *
      ptsIntegral (mCoordIdeal D.y) (fun (_ : Fin D.n) z => Real.log ((X.NbarQ B p q t).h z))
        (fun z => Real.log ((X.MUq B p q t').h z) - Real.log ((X.NbarQ B p q t).h z)) := by
    have e1 : X.omN B p q t = fun (_ : Fin D.n) z => (q : ℝ)⁻¹ * Real.log ((X.NbarQ B p q t).h z) := by
      funext j z
      simp only [ComponentSetting.omN]
      rw [div_eq_inv_mul]
    have e2 : X.wSt B p q t t' =
        fun z => (q : ℝ)⁻¹ * (Real.log ((X.MUq B p q t').h z) - Real.log ((X.NbarQ B p q t).h z)) := by
      funext z
      simp only [ComponentSetting.wSt]
      rw [div_eq_inv_mul]
    unfold ComponentSetting.I0
    rw [e1, e2, ptsIntegral_scale]
  unfold topMUc ComponentSetting.topN
  rw [← sub_div, div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [hI0, inv_pow]
  have hqn : (q : ℝ) ^ D.n ≠ 0 := by positivity
  field_simp
  ring
end StokesTelescope
end GroundTheory.Heights₂.Heights.LowerBoundFree
