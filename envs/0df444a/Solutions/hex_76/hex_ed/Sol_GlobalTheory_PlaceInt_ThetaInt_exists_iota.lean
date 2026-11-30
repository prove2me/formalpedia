-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.exists_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:34.723398+00:00
-- url     : https://prove2.me/submissions/e5ad7516-a952-47c6-a849-22ff53a90594

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
import Theorems.hex_54.hex_94.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_pt
import Theorems.hex_23.hex_cc.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_comp1
import Theorems.hex_78.hex_a1.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8a.hex_b0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_ev__a7884319006c
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_17.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_pair_points
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_fa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_sub
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
namespace GlobalTheory.PlaceInt.ThetaInt
section
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
private theorem actK_mul_eq_comp1 (a b : O) : B.actK K (a * b) = comp1 (B.actK K a) (B.actK K b) := by
  show mp K (B.A.act (a * b)) = comp1 (mp K (B.A.act a)) (mp K (B.A.act b))
  rw [B.A.mul_act]
  exact mp_comp1 K (B.A.act a) (B.A.act b) (B.A.const b)
end
end GlobalTheory.PlaceInt.ThetaInt
namespace GlobalTheory.PlaceInt
end GlobalTheory.PlaceInt
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h) (w : O) :
    ∃ jo : PS V 1 d, IsIota B K h w jo := by
  have gpK : ∀ a : O, GP (B.actK K a) := fun a => constantCoeff_baseChange_eq_zero K (B.A.const a)
  have g0 : GP (pt K (n := 2) d 0) := gp_pt 0
  have g1 : GP (pt K (n := 2) d 1) := gp_pt 1
  have hW1 := pair_points_zero_constant (gp_comp1 _ _ (gpK (-1)) g0) g1
  have hW2 := pair_points_zero_constant g0 (gp_comp1 _ _ (gpK (star (-1))) g1)
  have hD : ev ![comp1 (B.actK K (-1)) (pt K d 0), pt K d 1] h -
      ev ![pt K d 0, comp1 (B.actK K (star (-1))) (pt K d 1)] h ∈ intExp V d K hi 2 := by
    refine ⟨?_, B.ad (-1), hh.ad (-1)⟩
    rw [map_sub, gt_const_ev_eq _ hW1, gt_const_ev_eq _ hW2, sub_self]
  have hb : ∀ j, GP (![(pt V d 0 : Pt V 1 d), B.A.act (w * -1)] j) := pair_points_zero_constant (gp_pt 0) (B.A.const _)
  obtain ⟨-, u, hu⟩ := (ev_mem K hi _ hb hD)
  refine ⟨u, ?_⟩
  unfold IsIota
  rw [hu]
  congr 1
  have hW : (fun j => mp K (![(pt V d 0 : Pt V 1 d), B.A.act (w * -1)] j)) =
      ![pt K d 0, B.actK K (w * -1)] := by
    funext j
    fin_cases j
    · exact mp_pt K 0
    · rfl
  have p0 : GP (pt K (n := 1) d 0) := gp_pt 0
  have hV := pair_points_zero_constant p0 (gpK (w * -1))
  have hV1 := single_point_zero_constant (gpK (-1))
  have e1 : B.actK K (w * -1) = comp1 (B.actK K w) (B.actK K (-1)) := actK_mul_eq_comp1 K B w (-1)
  have e2 : comp1 (B.actK K (star (-1))) (B.actK K (w * -1)) = B.actK K w := by
    rw [← actK_mul_eq_comp1 K B]
    congr 1
    rw [star_neg, star_one]
    ring
  rw [hW, gt_ev_sub _ hV, gt_ev_ev' _ _ hV hW1, gt_ev_ev' _ _ hV hW2, eval_pair_points, eval_pair_points,
    evP_comp1 _ hV _ _ g0, evP_comp1 _ hV _ _ g1]
  simp only [evP_pt _ hV, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e2, gt_comp1_pt_right, FB.hL, gt_ev_ev' _ _ hV1 (pair_points_zero_constant p0 (gp_comp1 _ _ (gpK w) p0)), eval_pair_points,
    evP_comp1 _ hV1 _ _ p0]
  simp only [evP_pt _ hV1, Matrix.cons_val_zero, gt_comp1_pt_right, e1]
end GlobalTheory.PlaceInt.ThetaInt
