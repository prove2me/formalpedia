-- Prove2me | solution 1 for HalfMetricWeight.GlobalTheory.CompanionTheory.Dblock.HalfWeight.half_metWeight_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:44:25.039228+00:00
-- url     : https://prove2.me/submissions/cb90fdbb-1255-4497-b2a0-8bae4e27c33f

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_a2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHolo
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_0a.hex_87.Thm_GlobalTheory_AnRead_holoOn_iff
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_db.hex_f7.Thm_GlobalTheory_Ex_Arch_exists_log
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_99.hex_88.Thm_GlobalTheory_ProjVar_Var_pn_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c4.hex_22.Thm_P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HalfMetricWeight
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open HalfMetricWeight.GlobalTheory HalfMetricWeight.GlobalTheory.CompanionTheory HalfMetricWeight.GlobalTheory.CompanionTheory.Dblock HalfMetricWeight.GlobalTheory.CompanionTheory.Dblock.HalfWeight
namespace HalfMetricWeight.GlobalTheory.CompanionTheory.Dblock.HalfWeight
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (σ : F →+* ℂ) (D : ℕ) (A : FinHolAtlas D (Pts Y σ)), IsAlgAtlas A → ∀ (Δ : Y.Dv) (m : C.Met Y σ Δ) (hm : ∀ y, PosAt m y) (Q : LocPot (Pts Y σ)), IsPot id m Q → ∀ (x : Pts Y σ) (c : (toLB Δ).ι), x ∈ ptsIn Y.str σ ((toLB Δ).U c) → ∃ W : Set (Pts Y σ), IsOpen W ∧ x ∈ W ∧ ∃ G : Pts Y σ → ℂ, A.HoloOn W G ∧ ∀ z ∈ W, (metWeight Δ m hm).φ c z / 2 = Q.φ x z + (G z).re := by
  intro F _ _ C Y σ D A hA Δ m hm Q hQ x c hx
  obtain ⟨f, hf⟩ := hQ x
  have hxc : under x ∈ c.1.1 := mem_ptsIn.1 hx
  have hu : UnitAt (under x) (f * (c.1.2 : Y.Fn)) :=
    (c.2.2 _ hxc).generatesAt_iff.1 (hf x (Q.mem_U x)).1
  obtain ⟨U, hU, a, ea⟩ := hu.regAt.exists_fnOf
  have hxU : x ∈ ptsIn Y.str σ U := mem_ptsIn.2 hU
  have hv : ∀ z ∈ ptsIn Y.str σ U, ev Y.str σ U a z = ratVal (f * (c.1.2 : Y.Fn)) z := fun z hz => by
    rw [← ea, ratVal_fnOf hz]
  have hS : IsOpen (ptsIn Y.str σ U ∩ (Q.U x ∩ ptsIn Y.str σ ((toLB Δ).U c))) :=
    (isOpen_ptsIn _).inter ((Q.isOpen_U x).inter (isOpen_ptsIn _))
  have hH : hA.anRead.HoloOn (ptsIn Y.str σ U ∩ (Q.U x ∩ ptsIn Y.str σ ((toLB Δ).U c))) (ev Y.str σ U a) :=
    fun j => (hA.anRead.holoOn_ev U a j).mono fun v hv => ⟨hv.1, hv.2.1⟩
  obtain ⟨W, hW, hxW, hs, G, hG, e⟩ := AnRead.HoloOn.exists_log hH hS ⟨hxU, Q.mem_U x, hx⟩
    (by rw [hv x hxU]; exact ratVal_ne_zero hu)
  refine ⟨W, hW, hxW, G, (hA.holoOn_iff hA.anRead hW).2 hG, fun z hz => ?_⟩
  obtain ⟨hzU, hzQ, hzc⟩ := hs hz
  have hzc' : under z ∈ c.1.1 := mem_ptsIn.1 hzc
  have he := c.2.2 _ hzc'
  obtain ⟨hgen, -, hφ⟩ := hf z hzQ
  have hgen' : Δ.GeneratesAt (under z) f := hgen
  have huz : UnitAt (under z) (f * (c.1.2 : Y.Fn)) := he.generatesAt_iff.1 hgen'
  have hgi := CartierDiv.isEqn_iff_generatesAt_inv.1 he
  have hp := pn_pos_of_generatesAt (C := C) hgi (hm z)
  have hr : 0 < ‖ratVal (f * (c.1.2 : Y.Fn)) z‖ := norm_pos_iff.2 (ratVal_ne_zero huz)
  have e1 : f = (f * (c.1.2 : Y.Fn)) * ((c.1.2 : Y.Fn))⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  have e2 : C.pn Y σ Δ m (C.cx Y σ f) z =
      ‖ratVal (f * (c.1.2 : Y.Fn)) z‖ ^ 2 * C.pn Y σ Δ m (C.cx Y σ ((c.1.2 : Y.Fn))⁻¹) z := by
    rw [← C.pn_mul Y σ Δ m _ _ z huz.regAt hgi.regularAt, ← e1]
  have e3 : Q.φ x z = -(Real.log (C.pn Y σ Δ m (C.cx Y σ f) z) / 2) := hφ
  have e4 : (G z).re = Real.log ‖ratVal (f * (c.1.2 : Y.Fn)) z‖ := by rw [e z hz, hv z hzU]
  rw [metWeight_φ, e4, e3, e2, Real.log_mul (pow_pos hr 2).ne' hp.ne', Real.log_pow]
  push_cast
  ring
end HalfMetricWeight.GlobalTheory.CompanionTheory.Dblock.HalfWeight
