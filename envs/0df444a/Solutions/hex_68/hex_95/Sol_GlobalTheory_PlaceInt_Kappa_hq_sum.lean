-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.hq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:56:01.099557+00:00
-- url     : https://prove2.me/submissions/6b994aef-49cc-4d7c-80b6-e9cb43a9614b

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_act_eq_zero
import Theorems.hex_ff.hex_14.Thm_GlobalTheory_PlaceInt_Kappa_hq_zero_left
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_PlaceInt_Kappa_hq_zero_right
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_PlaceInt_Kappa_hq_add_left
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_PlaceInt_Kappa_hq_add_right
import Theorems.hex_10.hex_95.Thm_GlobalTheory_PlaceInt_Kappa_hq_act
import Theorems.hex_3a.hex_43.Thm_GlobalTheory_PlaceInt_Kappa_act_addOf
import Theorems.hex_0b.hex_74.Thm_GlobalTheory_PlaceInt_Kappa_add_act
import Theorems.hex_45.hex_f7.Thm_GlobalTheory_PlaceInt_Kappa_mul_act
import Theorems.hex_83.hex_5a.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_sumP_eq_zero
import Theorems.hex_8c.hex_3d.Thm_GlobalTheory_PlaceInt_Kappa_map_sumP
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_a2.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_zero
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Kappa
variable {V : Type} [CommRing V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d)
variable {B K h}
variable (B)
variable {B}
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution (hh : B.IsCanonGauge K h) (w0 : O) {n m : ℕ} (mu : Matrix (Fin n) (Fin n) O) (N : ℕ)
    (hmu : ∀ j k, ∑ i, star (mu i j) * mu i k = if j = k then (N : O) else 0)
    (x : Fin n → Pt V m d) (hx : ∀ j, GP (x j)) :
    ∑ i, hq K hi h (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))
        (comp1 (B.A.act w0) (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))) =
      N • ∑ j, hq K hi h (x j) (comp1 (B.A.act w0) (x j)) := by
  have ha : ∀ (a : O) {y : Pt V m d}, GP y → GP (comp1 (B.A.act a) y) :=
    fun a y hy => gp_comp1 _ _ (constantCoeff_act_eq_zero B a) hy
  let φ : Fin n → Fin n → (O →+ (PS K m d ⧸ intLog K hi m d)) := fun j k =>
    AddMonoidHom.mk' (fun a => hq K hi h (x j) (comp1 (B.A.act a) (x k))) fun a b => by
      rw [add_act B a b (hx k), hq_add_right hi hh (hx j) (ha a (hx k)) (ha b (hx k))]
  have e1 : ∀ i, hq K hi h (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))
        (comp1 (B.A.act w0) (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))) =
      ∑ j, ∑ k, φ j k (star (mu i j) * mu i k * w0) := by
    intro i
    have hy : ∀ j, GP (comp1 (B.A.act (mu i j)) (x j)) := fun j => ha _ (hx j)
    have hs := ha w0 (constantCoeff_sumP_eq_zero B hy)
    rw [map_sumP B (fun y => hq K hi h y _) (hq_zero_left hi hh hs)
      (fun a b h1 h2 => hq_add_left hi hh h1 h2 hs) hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sumP B (fun y => hq K hi h _ (comp1 (B.A.act w0) y))
      (by rw [gt_comp1_zero _ (constantCoeff_act_eq_zero B w0)]; exact hq_zero_right hi hh (hy j))
      (fun a b h1 h2 => by
        rw [act_addOf B w0 h1 h2]; exact hq_add_right hi hh (hy j) (ha _ h1) (ha _ h2)) hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq_act hi hh _ (hx j) (ha _ (hy k)), ← mul_act B _ _ (hx k), ← mul_act B _ _ (hx k)]
    change _ = hq K hi h (x j) (comp1 (B.A.act (star (mu i j) * mu i k * w0)) (x k))
    congr 3
    ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ k, ∑ i, φ j k (star (mu i j) * mu i k * w0) = if j = k then N • φ j k w0 else 0 := by
    intro k
    rw [← map_sum, ← Finset.sum_mul, hmu j k]
    split_ifs
    · rw [← nsmul_eq_mul, map_nsmul]
    · rw [zero_mul, map_zero]
  rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_ite_eq]
  simp [φ]
end GlobalTheory.PlaceInt.Kappa
