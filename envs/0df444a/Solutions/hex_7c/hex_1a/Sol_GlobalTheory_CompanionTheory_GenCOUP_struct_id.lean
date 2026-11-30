-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.struct_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:41.372929+00:00
-- url     : https://prove2.me/submissions/668b05a5-9a70-4148-a463-9d2e359801c3

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_3d.hex_42.Thm_GlobalTheory_CompanionTheory_GenCOUP_sum_root
import Theorems.hex_f8.hex_dd.Thm_GlobalTheory_CompanionTheory_GenCOUP_sum_cU
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_CompanionTheory_HCdecomp_Red_congr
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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



set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) (I J κ : Pos n) :
    ∑ k, tU lev I J k * cU lev p q k κ =
      ∑ j, tU lev I j κ * cU lev p q J j + ∑ i, tU lev i J κ * cU lev p q I i := by
  have hlt : ∀ {x y : Fin n}, lev x < lev y → x < y := fun h => hlev.reflect_lt h
  by_cases hI : inU lev I
  swap
  · have e1 : ∀ j k, tU lev I j k = 0 := fun j k => if_neg fun h => hI h.1
    have e2 : ∀ k, cU lev p q I k = 0 := fun k => if_neg hI
    simp [e1, e2]
  by_cases hJ : inU lev J
  swap
  · have e1 : ∀ i k, tU lev i J k = 0 := fun i k => if_neg fun h => hJ h.2.1
    have e2 : ∀ k, cU lev p q J k = 0 := fun k => if_neg hJ
    simp [e1, e2]
  obtain ⟨⟨a, b⟩, hab⟩ := I
  obtain ⟨⟨c, d⟩, hcd⟩ := J
  obtain ⟨⟨e, f⟩, hef⟩ := κ
  simp only [] at hab hcd hef
  have hI' : lev a < lev b := hI
  have hJ' : lev c < lev d := hJ
  have L : ∑ k, tU lev ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ k * cU lev p q k ⟨(e, f), hef⟩ =
      if b = c then (if q = a ∧ e = p ∧ f = d then 1 else 0) - (if d = p ∧ e = a ∧ f = q then 1 else 0) else 0 := by
    have h0 : ∀ h : b = c, a < d := fun h => hlt (by rw [h] at hI'; omega)
    have := sum_root (fun k : Pos n => cU lev p q k ⟨(e, f), hef⟩) (b = c) a d h0
    have e1 : ∀ k : Pos n, tU lev ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ k * cU lev p q k ⟨(e, f), hef⟩ =
        if b = c ∧ k.1 = (a, d) then cU lev p q k ⟨(e, f), hef⟩ else 0 := fun k => by
      by_cases hc : b = c ∧ k.1 = (a, d)
      · rw [if_pos hc, tU, if_pos ⟨hI, hJ, hc.1, by simp [hc.2], by simp [hc.2]⟩, one_mul]
      · rw [if_neg hc, tU, if_neg, zero_mul]
        rintro ⟨-, -, h1, h2, h3⟩
        exact hc ⟨h1, Prod.ext h2 h3⟩
    simp only [e1]
    rw [this]
    by_cases hbc : b = c
    · rw [dif_pos hbc, if_pos hbc, cU, if_pos (by show lev a < lev d; rw [hbc] at hI'; omega)]
      simp [adC]
    · rw [dif_neg hbc, if_neg hbc]
  have R1 : ∑ j, tU lev ⟨(a, b), hab⟩ j ⟨(e, f), hef⟩ * cU lev p q ⟨(c, d), hcd⟩ j =
      (if q = c ∧ b = p ∧ e = a ∧ f = d then 1 else 0) - (if d = p ∧ b = c ∧ e = a ∧ f = q then 1 else 0) := by
    have := sum_cU hlev hpq (fun j => tU lev ⟨(a, b), hab⟩ j ⟨(e, f), hef⟩) ⟨(c, d), hcd⟩ hJ
    simp only [smul_eq_mul] at this
    simp only [mul_comm (tU lev _ _ _)]
    rw [this]
    congr 1
    · by_cases hq : q = c
      · have hU : lev p < lev d := by rw [hpq, hq]; exact hJ'
        rw [dif_pos hq, tU]
        by_cases h : b = p ∧ e = a ∧ f = d
        · rw [if_pos ⟨hI, hU, h.1, h.2.1, h.2.2⟩, if_pos ⟨hq, h⟩]
        · rw [if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩, if_neg fun h' => h h'.2]
      · rw [dif_neg hq, if_neg fun h => hq h.1]
    · by_cases hd : d = p
      · have hU : lev c < lev q := by rw [← hpq, ← hd]; exact hJ'
        rw [dif_pos hd, tU]
        by_cases h : b = c ∧ e = a ∧ f = q
        · rw [if_pos ⟨hI, hU, h.1, h.2.1, h.2.2⟩, if_pos ⟨hd, h⟩]
        · rw [if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩, if_neg fun h' => h h'.2]
      · rw [dif_neg hd, if_neg fun h => hd h.1]
  have R2 : ∑ i, tU lev i ⟨(c, d), hcd⟩ ⟨(e, f), hef⟩ * cU lev p q ⟨(a, b), hab⟩ i =
      (if q = a ∧ b = c ∧ e = p ∧ f = d then 1 else 0) - (if b = p ∧ q = c ∧ e = a ∧ f = d then 1 else 0) := by
    have := sum_cU hlev hpq (fun i => tU lev i ⟨(c, d), hcd⟩ ⟨(e, f), hef⟩) ⟨(a, b), hab⟩ hI
    simp only [smul_eq_mul] at this
    simp only [mul_comm (tU lev _ _ _)]
    rw [this]
    congr 1
    · by_cases hq : q = a
      · have hU : lev p < lev b := by rw [hpq, hq]; exact hI'
        rw [dif_pos hq, tU]
        by_cases h : b = c ∧ e = p ∧ f = d
        · rw [if_pos ⟨hU, hJ, h.1, h.2.1, h.2.2⟩, if_pos ⟨hq, h⟩]
        · rw [if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩, if_neg fun h' => h h'.2]
      · rw [dif_neg hq, if_neg fun h => hq h.1]
    · by_cases hb : b = p
      · have hU : lev a < lev q := by rw [← hpq, ← hb]; exact hI'
        rw [dif_pos hb, tU]
        by_cases h : q = c ∧ e = a ∧ f = d
        · rw [if_pos ⟨hU, hJ, h.1, h.2.1, h.2.2⟩, if_pos ⟨hb, h⟩]
        · rw [if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩, if_neg fun h' => h h'.2]
      · rw [dif_neg hb, if_neg fun h => hb h.1]
  rw [L, R1, R2]
  by_cases h1 : b = c
  · subst h1
    have e1 : (if d = p ∧ b = b ∧ e = a ∧ f = q then (1 : ℂ) else 0) = if d = p ∧ e = a ∧ f = q then 1 else 0 :=
      if_congr (by tauto) rfl rfl
    have e2 : (if q = a ∧ b = b ∧ e = p ∧ f = d then (1 : ℂ) else 0) = if q = a ∧ e = p ∧ f = d then 1 else 0 :=
      if_congr (by tauto) rfl rfl
    have e3 : (if b = p ∧ q = b ∧ e = a ∧ f = d then (1 : ℂ) else 0) = if q = b ∧ b = p ∧ e = a ∧ f = d then 1 else 0 :=
      if_congr (by tauto) rfl rfl
    rw [if_pos rfl, e1, e2, e3]
    ring
  · have t : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → ((if P then (1 : ℂ) else 0) - if Q then 1 else 0) = 0 := by
      intro P Q _ _ h; simp [h]
    simp only [if_neg h1]
    have e0 : ¬(d = p ∧ b = c ∧ e = a ∧ f = q) := fun h => h1 h.2.1
    have e1 : ¬(q = a ∧ b = c ∧ e = p ∧ f = d) := fun h => h1 h.2.1
    rw [if_neg e0, if_neg e1]
    have := t (q = c ∧ b = p ∧ e = a ∧ f = d) (b = p ∧ q = c ∧ e = a ∧ f = d) (by tauto)
    rw [sub_zero, zero_sub, ← sub_eq_add_neg, this]
end GlobalTheory.CompanionTheory.GenCOUP
