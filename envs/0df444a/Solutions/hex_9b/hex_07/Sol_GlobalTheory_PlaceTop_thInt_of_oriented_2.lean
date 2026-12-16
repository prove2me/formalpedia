-- Prove2me | solution 2 for GlobalTheory.PlaceTop.thInt_of_oriented
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:51:16.371476+00:00
-- url     : https://prove2.me/submissions/fd5d9a91-987a-4214-8b73-f9f190cda768

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBoundStatement
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePowerStatement
import Definitions.hex_58.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightAssemblyClause
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_28.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeight
import Theorems.hex_48.hex_52.Thm_GlobalTheory_PlaceTop_vLa_int_mul_natCast
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_PlaceTop_thetaScalar_ne_zero
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_PjFree_isVal_vAt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5a.hex_b0.Thm_Formalism_L2_Pj_isVal_vAt
import Theorems.hex_e1.hex_96.Thm_Formalism_L2_Pj_recPJ_vAt_inc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f3.hex_1d.Thm_GlobalTheory_T_ramified_prime_loss_le_valuation_prime_power
import Theorems.hex_6c.hex_e8.Thm_GlobalTheory_T_thetaGenerator_place_valuation_bound
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_WWc_le_Mlat
import Theorems.hex_ad.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_le_val_of_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PlaceTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.PullbackSections
namespace GlobalTheory.PlaceTop
theorem _root_.solution (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (hO : Oriented T EX) (w : WeightFamilies.Wt D j) :
    GlobalTheory.RunIn.ThInt (recPJ h j hj) hinj EX w := by
  have hs := thetaScalar_ne_zero (recB h.toLawsCore) hinj EX w
  refine Pf.WWc_le_Mlat (recPJ h j hj) _ hs w ?_
  intro G hG la y
  have hG' : G.1 ∈ Submodule.span (𝓞 T.Q.c.F) (T.th j w) := hG
  refine (Pf.le_val_of_mem_span (isVal_vAt (y : T.PtA j la)) (fun g hg => ?_) _ hG').trans
    (recPJ_vAt_inc h j hj la y w G).ge
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (GlobalTheory.T.thetaGenerator_place_valuation_bound D T h j hj hinj EX hO w g hg la y)
  have h1 := GlobalTheory.T.ramified_prime_loss_le_valuation_prime_power D T.Q.c.F la j w _ _ le_rfl le_rfl
  have h2 := vLa_int_mul_natCast (K := T.Q.c.F) la (nnW (recB h.toLawsCore) hinj EX w) _ hs
  have h3 : ((vAdd la ((GlobalTheory.RunIn.sOf (recB h.toLawsCore) hinj EX w : 𝓞 (recB h.toLawsCore).KO) :
      (recB h.toLawsCore).KO) : ℤ) : ℝ) = _ := congrArg (fun z : ℤ => (z : ℝ)) h2
  rw [h3, Int.cast_add]
  exact neg_le_neg ((add_comm _ _).le.trans (add_le_add le_rfl h1))
end GlobalTheory.PlaceTop
