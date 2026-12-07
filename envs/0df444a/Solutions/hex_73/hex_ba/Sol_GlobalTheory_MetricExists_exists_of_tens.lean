-- Prove2me | solution 1 for GlobalTheory.MetricExists.exists_of_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:31:17.744828+00:00
-- url     : https://prove2.me/submissions/5525ae24-737b-4784-a693-eb2d479aa798

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDiv
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMetricLineBundle
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2f.hex_ae.Thm_P2M_GlobalTheory_Weight_ofPairs___72688fd7f035
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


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
open CategoryTheory AlgebraicGeometry Set ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.CechPic
open Filter Topology
open GlobalTheory GlobalTheory.MetricExists
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
namespace GlobalTheory.MetricExists
theorem _root_.solution {B : LB X} (hB : B.IsLB) (M N : HermLB p) (h : N.B = tens B M.B) :
    ∃ L : HermLB p, L.B = B := by
  obtain ⟨_, hN, χ, hc, hj⟩ := N
  obtain rfl : _ = tens B M.B := h
  have e (σ : k →+* ℂ) (a : B.ι) (b : M.B.ι) (y : CxPts p σ) (ha : y ∈ ptsIn p σ (B.U a))
      (hb : y ∈ ptsIn p σ (M.B.U b)) :
      (Weight.cancel hB (χ σ) (M.φ σ)).φ a y = (χ σ).φ (a, b) y + -(M.φ σ).φ b y :=
    (Weight.ofPairs_φ ha hb).trans (sub_eq_add_neg _ _)
  refine ⟨⟨B, hB, fun σ => Weight.cancel hB (χ σ) (M.φ σ), fun σ a y ha => ?_,
    fun σ σ' a y y' hy ha => ?_⟩, rfl⟩
  · have hb := mem_pick M.isLB y
    have hab : y ∈ ptsIn p σ (B.U a ⊓ M.B.U (pick M.isLB y)) := mem_ptsIn_inf.2 ⟨ha, hb⟩
    refine ((hc σ (a, _) y hab).add (M.cInf σ _ y hb).neg).congr ?_
    filter_upwards [(isOpen_ptsIn _).mem_nhds hab] with z hz
    exact e σ a _ z (mem_ptsIn_inf.1 hz).1 (mem_ptsIn_inf.1 hz).2
  · have hb := mem_pick M.isLB y
    have hab : y ∈ ptsIn p σ (B.U a ⊓ M.B.U (pick M.isLB y)) := mem_ptsIn_inf.2 ⟨ha, hb⟩
    rw [e σ a _ y ha hb, e σ' a _ y' ((mem_ptsIn_iff_of_conj hy).2 ha) ((mem_ptsIn_iff_of_conj hy).2 hb)]
    exact congrArg₂ (· + -·) (hj σ σ' (a, _) y y' hy hab) (M.conj σ σ' _ y y' hy hb)
end GlobalTheory.MetricExists
