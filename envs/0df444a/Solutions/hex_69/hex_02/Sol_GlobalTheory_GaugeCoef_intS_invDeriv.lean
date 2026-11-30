-- Prove2me | solution 1 for GlobalTheory.GaugeCoef.intS_invDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:46:21.846124+00:00
-- url     : https://prove2.me/submissions/e90d392b-dc4e-45a3-98f9-da883d8fa609

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_d1.hex_2e.Thm_P2M_GlobalTheory_GaugeCoef_intS_X__3d36db704e83
import Theorems.hex_61.hex_78.Thm_GlobalTheory_GaugeCoef_intS_inT
import Theorems.hex_54.hex_fb.Thm_GlobalTheory_GaugeCoef_inT_alongCv
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_GaugeCoef_addP_zero
import Theorems.hex_99.hex_85.Thm_GlobalTheory_GaugeCoef_van_defect
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_GaugeCoef_axis_const
import Theorems.hex_9c.hex_44.Thm_GlobalTheory_GaugeCoef_pderiv_hCv
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_4a.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_van_univ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_FormalCalc_pderiv_subst
import Theorems.hex_3b.hex_34.Thm_GlobalTheory_RowLaw_AddCurve_formalAdd_const
import Theorems.hex_ae.hex_1e.Thm_GlobalTheory_RowLaw_AddCurve_gp_const
import Theorems.hex_d9.hex_1f.Thm_GlobalTheory_RowLaw_AddCurve_intS_pderiv
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_RowLaw_AddCurve_intS_subst
import Theorems.hex_28.hex_36.Thm_GlobalTheory_RowLaw_AddCurve_lg_const
import Theorems.hex_48.hex_09.Thm_GlobalTheory_RowLaw_AddCurve_pair_const
import Theorems.hex_ee.hex_ee.Thm_GlobalTheory_RowLaw_AddCurve_pderiv_subst_eq_zero
import Theorems.hex_91.hex_21.Thm_GlobalTheory_RowLaw_AddCurve_subst_addP
import Theorems.hex_58.hex_7a.Thm_GlobalTheory_RowLaw_AddCurve_subst_eq_zero_of_van
import Theorems.hex_2d.hex_c3.Thm_GlobalTheory_RowLaw_AddCurve_subst_pderiv_hAt
import Theorems.hex_1f.hex_d1.Thm_GlobalTheory_RowLaw_AddCurve_subst_sg
import Theorems.hex_b0.hex_ef.Thm_GlobalTheory_RowLaw_AddCurve_van_pderiv_mvExp
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_76.hex_62.Thm_GlobalTheory_RowVal_intS_zero
import Theorems.hex_30.hex_9f.Thm_P2M_GlobalTheory_FormalCalc_subst_sum__4ef444666b63
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open GlobalTheory GlobalTheory.GaugeCoef
open scoped BigOperators
open Classical MvPowerSeries Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLaw.AddCurve GlobalTheory.CurveJet GlobalTheory.PlaceProj
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace GlobalTheory.GaugeCoef
theorem _root_.solution {X : RawChart C d I κ} {V : VF C} (h : RLaw X V) {γ : κ → PowerSeries C} (hγ : IsCv V γ)
    (i : κ) : IntS V (-inT κ (alongCv γ (X.sg (Pi.single i 1))) -
      ∑ j, pderiv C (some j) (hCv X γ) * rename some (invM X j i)) := by
  have hγ0 := fun i => (hγ i).1
  have hΓ := fun x => constantCoeff_inT κ (hγ0 x)
  let c : Fin 3 × κ → MvPowerSeries (Option κ) C := fun p =>
    if p.1 = 0 then inT κ (γ p.2) else if p.1 = 1 then MvPowerSeries.X (some p.2) else 0
  have hc : ∀ p, constantCoeff (c p) = 0 := fun p => by
    simp only [c]
    split_ifs
    exacts [hΓ _, constantCoeff_X _, map_zero _]
  have hci : ∀ p, IntS V (c p) := fun p => by
    simp only [c]
    split_ifs
    exacts [intS_inT (hγ _).2, intS_X' _, GlobalTheory.RowVal.intS_zero]
  have hc2 : ∀ x, c (2, x) = 0 := fun x => by simp [c]
  have hS := hasSubst_of_constantCoeff_zero hc
  have s0 : ∀ x, subst c (gp C κ (0 : Fin 3) x) = inT κ (γ x) := fun x => by simp [gp, subst_X hS, c]
  have s1 : ∀ x, subst c (gp C κ (1 : Fin 3) x) = MvPowerSeries.X (some x) := fun x => by simp [gp, subst_X hS, c]
  have s2 : ∀ x, subst c (gp C κ (2 : Fin 3) x) = 0 := fun x => by simp [gp, subst_X hS, c]
  have hA := formalAdd_const h (gp_const (C := C) (κ := κ) (1 : Fin 3)) (gp_const 2)
  have sA : ∀ x, subst c (addP X (gp C κ (1 : Fin 3)) (gp C κ 2) x) = MvPowerSeries.X (some x) := fun x => by
    rw [subst_addP h (gp_const 1) (gp_const 2) hc]
    simp only [s1, s2]
    unfold addP
    have z : ∀ y, subst (fun _ : κ => (0 : MvPowerSeries (Option κ) C)) (X.lg y) = 0 := fun y =>
      subst_eq_zero_of_van (T := Set.univ) (fun _ => map_zero _) (fun _ _ => rfl) (van_univ (lg_const h y))
    simp only [z, add_zero]
    exact addP_zero h (fun _ => constantCoeff_X _) x
  have d0 : ∀ x, pderiv C ((2 : Fin 3), i) (gp C κ (0 : Fin 3) x) = 0 := fun x => pderiv_X_of_ne (by simp)
  have d1 : ∀ x, pderiv C ((2 : Fin 3), i) (gp C κ (1 : Fin 3) x) = 0 := fun x => pderiv_X_of_ne (by simp)
  have sM : ∀ j, subst c (pderiv C ((2 : Fin 3), i) (addP X (gp C κ (1 : Fin 3)) (gp C κ 2) j)) =
      rename some (invM X j i) := fun j => by
    let e : Fin 2 × κ → MvPowerSeries (Fin 3 × κ) C := fun p => if p.1 = 0 then gp C κ 1 p.2 else gp C κ 2 p.2
    have he : ∀ p, constantCoeff (e p) = 0 := pair_const (gp_const 1) (gp_const 2)
    have hE := hasSubst_of_constantCoeff_zero he
    have e1 : addP X (gp C κ (1 : Fin 3)) (gp C κ 2) j = subst e (addP X (gp C κ (0 : Fin 2)) (gp C κ 1) j) := by
      rw [subst_addP h (gp_const 0) (gp_const 1) he]
      congr 1 <;> funext y
      · exact ((subst_X hE ((0 : Fin 2), y)).trans (if_pos rfl)).symm
      · exact ((subst_X hE ((1 : Fin 2), y)).trans (if_neg (by simp))).symm
    rw [e1, FormalCalc.pderiv_subst hE, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [e, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, d1, mul_zero, Finset.sum_const_zero,
      zero_add]
    rw [Finset.sum_eq_single i]
    · rw [show pderiv C ((2 : Fin 3), i) (gp C κ (2 : Fin 3) i) = 1 from pderiv_X_self, mul_one,
        subst_comp_subst_apply hE hS, invM, rename_eq_subst,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero axis_const) (HasSubst.X_comp _)]
      congr 1
      funext p
      simp only [e]
      split_ifs
      · rw [s1, subst_X (HasSubst.X_comp _)]
        rfl
      · rw [s2, ← coe_substAlgHom (HasSubst.X_comp _), map_zero]
    · intro x _ hx
      rw [show pderiv C ((2 : Fin 3), i) (gp C κ (2 : Fin 3) x) = 0 from pderiv_X_of_ne (by simpa using hx), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 := intS_subst hc hci (intS_pderiv h.ph2 ((2 : Fin 3), i))
  have h2 := subst_eq_zero_of_van hc (fun s (hs : s.1 = 2) => by
    rw [show s = (2, s.2) from Prod.ext hs rfl]; exact hc2 _) (van_pderiv_mvExp (van_defect h) ((2 : Fin 3), i))
  rw [subst_sub hS, sub_eq_zero] at h2
  have t1 : pderiv C ((2 : Fin 3), i) (hAt X (gp C κ (0 : Fin 3)) (gp C κ 1)) = 0 :=
    pderiv_subst_eq_zero (pair_const (gp_const 0) (gp_const 1)) (fun p => by
      split_ifs
      exacts [d0 _, d1 _]) _
  have hP := hasSubst_of_constantCoeff_zero (pair_const (gp_const (C := C) (κ := κ) (0 : Fin 3)) hA)
  have t3 : subst c (pderiv C ((2 : Fin 3), i) (hAt X (gp C κ 0) (addP X (gp C κ 1) (gp C κ 2)))) =
      ∑ j, pderiv C (some j) (hCv X γ) * rename some (invM X j i) := by
    unfold hAt
    rw [FormalCalc.pderiv_subst hP, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, d0, mul_zero, Finset.sum_const_zero,
      zero_add]
    rw [FormalCalc.subst_sum' hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [subst_mul hS, sM, pderiv_hCv X hγ0, subst_comp_subst_apply hP hS]
    congr 2
    funext p
    split_ifs
    exacts [s0 _, sA _]
  rw [h2, map_sub, map_add, t1, zero_add, subst_sub hS, subst_pderiv_hAt X (gp_const 0) i d0 hc hc2, t3] at h1
  rw [inT_alongCv κ hγ0, subst_sg X _ hΓ, neg_neg, Finset.sum_eq_single i]
  · simpa only [s0, Pi.single_eq_same, one_smul] using h1
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end GlobalTheory.GaugeCoef
