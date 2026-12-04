-- Prove2me | solution 1 for CompanionTheory.Zuck.zuckerman_library_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:05:28.133616+00:00
-- url     : https://prove2.me/submissions/3bb126c9-858a-4c16-9d56-6bef143475ee

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Definitions.hex_0a.hex_ed.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanLibraryBounds
import Theorems.hex_91.hex_ee.Thm_CompanionTheory_Zuck_dsigW_SK
import Theorems.hex_79.hex_de.Thm_CompanionTheory_LimBd_SchurHpk_forth_mem
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_96.Thm_PI_UnitaryGroupMassFormula_CapelliEig_unitary_Hecke_group
import Theorems.hex_68.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_decSm
import Theorems.hex_34.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_exists_large_gap
import Theorems.hex_6e.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_props_large_gap
import Theorems.hex_ae.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_G2_zuckerman_dual_tensor_exists
import Theorems.hex_37.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_G2_zuckerman_tensor_exists
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.Zuck
theorem _root_.solution : Lib thr where
  zg := fun n ε μ H _ _ _ σ hμ hσ h hg ht =>
    have ht' : G2.thrS ε + 1 < h := lt_of_le_of_lt (by unfold thr; linarith [le_max_right (thrStar ε) (G2.thrS ε)]) ht
    ⟨G2.zuckerman_tensor_exists n ε μ H σ hμ hσ h hg ht', G2.zuckerman_dual_tensor_exists n ε μ H σ hμ hσ h hg ht'⟩
  dec := by
    intro k r ε μ U h m hU hg ht
    obtain ⟨C, Ws, hWs, hC⟩ := DecInf.decSm hU.1 hg m
      (lt_of_le_of_lt (by unfold thr; linarith [le_max_left (thrStar ε) (G2.thrS ε)]) ht) (σ := U.R.σ) hU.2
    refine ⟨C, Ws, fun W hW => (hWs W hW).2, fun u hu v hv g hg' => ?_⟩
    have h1 := hC u hu v hv g hg'
    simp only [dsigW_SK] at h1
    exact h1
  uniq := by
    intro k r ε μ R R' h hR hR' hg ht
    have h2 : 2 * ((2 * r + k + 1 : ℕ) : ℝ) < h :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right (thrStar ε) (G2.thrS ε))) ht
    obtain ⟨P, hP, hd⟩ := hR.2
    obtain ⟨P', hP', hd'⟩ := hR'.2
    have hU' := CompanionTheory.LimBd.SchurHpk.isURepOn_of_ds hR'.2
    obtain ⟨e, he⟩ := (G2.discrete_series_props_large_gap _ ε μ hR.1 h hg h2 R.H (fun g => R.σ (P⁻¹ * g * P)) hd).2.2.2.2 R'.H
      (fun g => R'.σ (P'⁻¹ * g * P')) hd'
    have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.1.1
    have hPu' : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det _).1 hP'.1.1
    have hb : P⁻¹ * P' ∈ GG k r := by
      have h1 : P⁻¹ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hPu, conjTranspose_one]
      show (P⁻¹ * P')ᴴ * PI.UpqRep.Hpk k r * (P⁻¹ * P') = PI.UpqRep.Hpk k r
      calc (P⁻¹ * P')ᴴ * PI.UpqRep.Hpk k r * (P⁻¹ * P')
          = P'ᴴ * (P⁻¹ᴴ * Pᴴ) * PI.UpqRep.Jm ε * (P * P⁻¹) * P' := by
            rw [← hP.1.2]; simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_nonsing_inv _ hPu, Matrix.mul_one, Matrix.mul_one, hP'.1.2]
    obtain ⟨-, ha, hmul⟩ := PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r _ hb
    have hab : (P⁻¹ * P')⁻¹ = P'⁻¹ * P := by rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hPu]
    rw [hab] at ha
    have hba : P⁻¹ * P' * (P'⁻¹ * P) = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hPu', Matrix.nonsing_inv_mul _ hPu]
    have hab' : P'⁻¹ * P * (P⁻¹ * P') = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hPu, Matrix.nonsing_inv_mul _ hPu']
    have hm : ∀ a ∈ GG k r, ∀ b ∈ GG k r, ∀ x, R'.σ (a * b) x = R'.σ a (R'.σ b x) := fun a ha b hb x => by
      rw [hU'.1.2 a ha b hb]; rfl
    let f : R'.H ≃ₗᵢ[ℂ] R'.H := LinearIsometryEquiv.ofSurjective
      ⟨(R'.σ (P⁻¹ * P') : R'.H →ₗ[ℂ] R'.H), hU'.2.1 _ hb⟩ fun y => ⟨R'.σ (P'⁻¹ * P) y, by
        show R'.σ (P⁻¹ * P') (R'.σ (P'⁻¹ * P) y) = y
        rw [← hm _ hb _ ha, hba, hU'.1.1]; rfl⟩
    refine ⟨e.trans f, fun g hg x => ?_⟩
    have h3 := he _ (CompanionTheory.LimBd.SchurHpk.forth_mem hP.1 hg) x
    simp only [CompanionTheory.LimBd.SchurHpk.back_forth hP.1] at h3
    show R'.σ (P⁻¹ * P') (e (R.σ g x)) = R'.σ g (R'.σ (P⁻¹ * P') (e x))
    have hag := (PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r _ ha).2.2 _ hg
    have e1 : P'⁻¹ * (P * g * P⁻¹) * P' = P'⁻¹ * P * g * (P⁻¹ * P') := by simp only [Matrix.mul_assoc]
    rw [h3, e1, ← hm _ hb _ ((PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r _ hag).2.2 _ hb), ← hm _ hg _ hb,
      ← Matrix.mul_assoc (P⁻¹ * P') (P'⁻¹ * P * g), ← Matrix.mul_assoc (P⁻¹ * P') (P'⁻¹ * P), hba, Matrix.one_mul]
  exist := by
    intro k r ε μ μ' R h hR hμ' hg ht
    obtain ⟨P, hP, -⟩ := hR.2
    have h1 : G2.thrS ε < h := lt_of_le_of_lt (le_max_right (thrStar ε) (G2.thrS ε)) ht
    have h2 : (0 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) * (S7.q0 ε : ℝ) := by positivity
    have h3 := Real.sqrt_nonneg (2 * (S7.q0 ε : ℝ))
    obtain ⟨H, _, _, σ, hσ⟩ := G2.discrete_series_exists_large_gap _ ε μ' hμ' h hg (Or.inr (max_lt ((le_max_left _ _).trans_lt h1)
      (by have := (le_max_right _ _).trans_lt h1; linarith)))
    have := hσ.1
    refine ⟨{ H := H, σ := fun g => σ (P * g * P⁻¹) }, hμ', P, hP, ?_⟩
    have e : (fun g => σ (P * (P⁻¹ * g * P) * P⁻¹)) = σ :=
      funext fun g => congrArg σ (CompanionTheory.LimBd.SchurHpk.forth_back hP.1 g)
    show PI.UpqRep.IsDS ε μ' fun g => σ (P * (P⁻¹ * g * P) * P⁻¹)
    rw [e]
    exact hσ
end CompanionTheory.Zuck
