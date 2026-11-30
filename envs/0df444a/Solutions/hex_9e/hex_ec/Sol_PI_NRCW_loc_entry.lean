-- Prove2me | solution 1 for PI.NRCW.loc_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:46:07.516877+00:00
-- url     : https://prove2.me/submissions/a5841d1a-72eb-4246-90fd-1b66c47d2e15

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Definitions.hex_35.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXFinsetSum
import Theorems.hex_68.hex_6f.Thm_PI_NRCW_frame_d_mem
import Theorems.hex_91.hex_55.Thm_PI_NRCW_coefX_finset_sum
import Theorems.hex_47.hex_46.Thm_PI_NRCW_frameAct_one
import Theorems.hex_b3.hex_db.Thm_PI_NRCW_fmat_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_e1.Thm_P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
import Theorems.hex_ea.hex_3a.Thm_PI_NRCW_LP_map
import Theorems.hex_fc.hex_94.Thm_PI_NRCW_LP_sum
import Theorems.hex_c3.hex_38.Thm_PI_NRCW_Xa_le_X
import Theorems.hex_c7.hex_d8.Thm_PI_NRCW_coefX_add
import Theorems.hex_ba.hex_52.Thm_PI_NRCW_coefX_eq_zero
import Theorems.hex_45.hex_dd.Thm_PI_NRCW_coefX_smul
import Theorems.hex_03.hex_3b.Thm_PI_NRCW_coefX_smul_e
import Theorems.hex_e4.hex_d8.Thm_PI_NRCW_coefX_sum
import Theorems.hex_2b.hex_82.Thm_PI_NRCW_coef_intP
import Theorems.hex_8b.hex_24.Thm_PI_NRCW_coef_intP_g
import Theorems.hex_5d.hex_0b.Thm_PI_NRCW_e_mem_LP
import Theorems.hex_b7.hex_06.Thm_PI_NRCW_e_mem_X
import Theorems.hex_13.hex_8b.Thm_PI_NRCW_frame_castSucc
import Theorems.hex_9f.hex_23.Thm_PI_NRCW_frame_last
import Theorems.hex_5e.hex_81.Thm_PI_NRCW_nlam_frame_mem
import Theorems.hex_67.hex_33.Thm_PI_NRCW_nlam_gLam
import Theorems.hex_65.hex_18.Thm_PI_NRCW_nlam_mem
import Theorems.hex_fa.hex_22.Thm_PI_NRCW_smul_mem_localization
import Theorems.hex_4d.hex_5c.Thm_PI_NRCW_sub_mem_localization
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
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution (D : D7) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (G : LFlag (VS D) D.R.rS T)
    (G₁ G₂ : LFlag (VS D) D.R.rS T') (n m : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hn : n ∈ NLam Λ G)
    (hm : m ∈ NLam Λ G₁) (hfr : ∀ a, frame G₂ a = n (m (frame G₁ a))) (hC : IsFixedConv Λ (gS D) G)
    (hC₁ : IsFixedConv Λ (gS D) G₁) (hA1 : AdmWit Λ (gS D) G G₁ 1) (hA2 : AdmWit Λ (gS D) G G₂ 1)
    (hz₁ : G₁.fl.z ∈ Λ) (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal)
    (hg : ((gS D : ℕ) : D.host.E) ≠ 0) (a : Fin D.R.rS) :
    IntP P ((fmat D G n a.castSucc a.succ + fmat D G₁ m a.castSucc a.succ) / (gS D : D.host.E)) := by
  set b := a.succ with hb
  have hw : ∀ c, frame G₁ c - frame G c ∈ LP P (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by
    intro c
    have := hA1.2.2 c P hP
    rw [frameAct_one] at this
    exact this
  have hw2 : ∀ c, frame G₂ c - frame G c ∈ LP P (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by
    intro c
    have := hA2.2.2 c P hP
    rw [frameAct_one] at this
    exact this
  have hwe : ∀ c : Fin D.R.rS, G₁.fl.e c - G.fl.e c ∈ LP P (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by
    intro c
    have := hw c.castSucc
    rw [frame_castSucc, frame_castSucc] at this
    exact this
  have hf1LP : ∀ c, frame G₁ c ∈ LP P Λ := by
    intro c
    induction c using Fin.lastCases with
    | last => rw [frame_last]; exact mem_localization_of_mem₃ P hz₁
    | cast i => rw [frame_castSucc]; exact e_mem_LP P hC₁ hP i
  have hd'X := frame_d_mem G₁ hm b
  have hmLP : m (frame G₁ b) - frame G₁ b ∈ LP P Λ :=
    sub_mem_localization P (LP_map P (m : (VS D).V →ₗ[D.host.E] (VS D).V) (fun v hv => nlam_mem hm hv) (hf1LP b)) (hf1LP b)
  have hM'int : ∀ c, IntP P (G₁.fl.coefX (m (frame G₁ b) - frame G₁ b) c) :=
    fun c => coef_intP P hC₁ hP hmLP hd'X c
  have hd'sum : m (frame G₁ b) = frame G₁ b + ∑ c, G₁.fl.coefX (m (frame G₁ b) - frame G₁ b) c • G₁.fl.e c := by
    rw [coefX_sum _ hd'X]; abel
  have hM'zero : ∀ c : Fin D.R.rS, a.val < c.val → G₁.fl.coefX (m (frame G₁ b) - frame G₁ b) c = 0 := by
    intro c hac
    have hr : a.val + 1 < D.R.rS := by have := c.isLt; omega
    have hbi : b = (⟨a.val + 1, hr⟩ : Fin D.R.rS).castSucc := Fin.ext rfl
    rw [hbi, frame_castSucc]
    exact coefX_eq_zero _ ((nlam_frame_mem G₁ hm).1 _) c (by simp; omega)
  set M' := fun c => G₁.fl.coefX (m (frame G₁ b) - frame G₁ b) c with hM'
  set Y := (n (frame G b) - frame G b) + ∑ c, M' c • G.fl.e c + ∑ c, M' c • (n (G.fl.e c) - G.fl.e c) with hY
  have hYeq : Y = (frame G₂ b - frame G b) - (frame G₁ b - frame G b) + (frame G₁ b - frame G b) -
      n (frame G₁ b - frame G b) - n (∑ c, M' c • (G₁.fl.e c - G.fl.e c)) := by
    rw [hY, hfr b, hd'sum]
    simp only [map_add, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  have hYLg : Y ∈ LP P (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by
    rw [hYeq]
    refine sub_mem (sub_mem (add_mem (sub_mem (hw2 b) (hw b)) (hw b)) ?_) ?_
    · exact LP_map P (n : (VS D).V →ₗ[D.host.E] (VS D).V) (nlam_gLam hn _) (hw b)
    · exact LP_map P (n : (VS D).V →ₗ[D.host.E] (VS D).V) (nlam_gLam hn _)
        (LP_sum P _ _ fun c _ => smul_mem_localization P (hM'int c) (hwe c))
  have hdX : ∀ c : Fin D.R.rS, n (G.fl.e c) - G.fl.e c ∈ G.fl.X := fun c => Xa_le_X _ _ ((nlam_frame_mem G hn).1 c)
  have hYX : Y ∈ G.fl.X := by
    refine add_mem (add_mem (frame_d_mem G hn b) (Submodule.sum_mem _ fun c _ => ?_))
      (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hdX c))
    exact Submodule.smul_mem _ _ (e_mem_X _ c)
  have hcoef := coef_intP_g P hC hP hg hYLg hYX a
  have hYa : G.fl.coefX Y a = fmat D G n a.castSucc a.succ + fmat D G₁ m a.castSucc a.succ := by
    rw [fmat_sup, fmat_sup, hY]
    rw [coefX_add _ (add_mem (frame_d_mem G hn b) (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (e_mem_X _ c)))
      (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hdX c)),
      coefX_add _ (frame_d_mem G hn b) (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (e_mem_X _ c)),
      coefX_finset_sum _ _ _ (fun c => Submodule.smul_mem _ _ (e_mem_X _ c)),
      coefX_finset_sum _ _ _ (fun c => Submodule.smul_mem _ _ (hdX c))]
    have h3 : ∑ c, G.fl.coefX (M' c • (n (G.fl.e c) - G.fl.e c)) a = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [coefX_smul _ (hdX c)]
      by_cases hac : a.val < c.val
      · rw [show M' c = 0 from hM'zero c hac, zero_mul]
      · rw [coefX_eq_zero _ ((nlam_frame_mem G hn).1 c) a (by omega), mul_zero]
    rw [h3, add_zero]
    simp only [coefX_smul_e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [← hYa]
  exact hcoef
end PI.NRCW
