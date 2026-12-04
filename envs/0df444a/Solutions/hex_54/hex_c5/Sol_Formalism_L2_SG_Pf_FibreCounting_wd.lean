-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:21:16.829326+00:00
-- url     : https://prove2.me/submissions/d2fb9538-30a4-4110-837b-9146874b2928

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_d1.hex_a7.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_X
import Theorems.hex_75.hex_60.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_P
import Theorems.hex_35.hex_63.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_triv
import Theorems.hex_6b.hex_4c.Thm_Formalism_L2_SG_Pf_FibreCounting_indL_zero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_af.hex_fa.Thm_Formalism_L2_SG_Pf_FibreCounting_conj_nilp
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_SG_Pf_FibreCounting_gmap_inv_of
import Theorems.hex_a7.hex_a5.Thm_Formalism_L2_SG_Pf_FibreCounting_indL_mk
import Theorems.hex_fd.hex_6a.Thm_Formalism_L2_SG_Pf_FibreCounting_indL_pow
import Theorems.hex_d4.hex_4d.Thm_Formalism_L2_SG_Pf_FibreCounting_inv_fix
import Theorems.hex_d6.hex_69.Thm_Formalism_L2_SG_Pf_FibreCounting_stabF_of_fix
import Theorems.hex_1f.hex_b0.Thm_Formalism_L2_SG_Pf_FibreCounting_unip_fin
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_gmap_one_sat
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
variable {F0'}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {Λ Λ₀ : Submodule (𝓞 D.host.E) (VS D).V} {γ₀ n n' ν ν' c c' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NLam Λ (lf D F)) (hn' : n' ∈ NLam Λ (lf D F))
    (hν : ν ∈ NLam Λ₀ (lf D F0')) (hν' : ν' ∈ NLam Λ₀ (lf D F0'))
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hc' : c' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hg : Formalism.HermitianLatticesTheory.gmap c Λ₀ = Λ₀) (hg' : Formalism.HermitianLatticesTheory.gmap c' Λ₀ = Λ₀)
    (hfix : ∀ a, c (F0'.fvec a) = F0'.fvec a) (hfix' : ∀ a, c' (F0'.fvec a) = F0'.fvec a)
    (he : n * γ₀ * ν * c = n' * γ₀ * ν' * c') [Finite (autLz D F0' Λ₀)] :
    ∀ y ∈ perpS (VS D) F0'.X, c y - c' y ∈ F0'.X := by
  set d := c' * c⁻¹ with hddef
  have hd : d ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := Subgroup.mul_mem _ hc' (Subgroup.inv_mem _ hc)
  have hdfix : ∀ a, d (F0'.fvec a) = F0'.fvec a := by
    intro a; show c' (c⁻¹ _) = _; rw [inv_fix F0' hfix a, hfix' a]
  have hdg : Formalism.HermitianLatticesTheory.gmap d Λ₀ = Λ₀ := by
    rw [hddef, Formalism.L2.SG.Pf.gmap_mul_sat, gmap_inv_of hg, hg']
  set g := γ₀⁻¹ * (n'⁻¹ * n) * γ₀ with hgdef
  have hgd : g = ν' * d * ν⁻¹ := by
    calc g = γ₀⁻¹ * n'⁻¹ * (n * γ₀ * ν * c) * c⁻¹ * ν⁻¹ := by rw [hgdef]; group
      _ = γ₀⁻¹ * n'⁻¹ * (n' * γ₀ * ν' * c') * c⁻¹ * ν⁻¹ := by rw [he]
      _ = ν' * d * ν⁻¹ := by rw [hddef]; group
  have hnil : ((g : (VS D).V →ₗ[D.host.E] (VS D).V) - 1) ^ (2 * D.R.rS + 1) = 0 :=
    conj_nilp (Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_inv hn') hn) γ₀
  have hdP := perp_maps F0' hd hdfix
  have hdX : ∀ y ∈ F0'.X, d y ∈ F0'.X := fun y hy => by rw [fix_X F0' hdfix y hy]; exact hy
  have hνi := Formalism.L2.SG.Pf.nlamPf_inv hν
  have hgapp : ∀ y, g y = ν' (d (ν⁻¹ y)) := fun y => by rw [hgd]; rfl
  have hgP : ∀ y ∈ perpS (VS D) F0'.X, g y ∈ perpS (VS D) F0'.X := fun y hy => by
    rw [hgapp]; exact nlam_P hν' _ (hdP _ (nlam_P hνi _ hy))
  have hgX : ∀ y ∈ F0'.X, g y ∈ F0'.X := fun y hy => by
    rw [hgapp]; exact nlam_X hν' _ (hdX _ (nlam_X hνi _ hy))

  have hgdX : ∀ y ∈ perpS (VS D) F0'.X, g y - d y ∈ F0'.X := by
    intro y hy
    have ha := nlam_triv hνi y hy
    have e1 : d (ν⁻¹ y) = d y + (ν⁻¹ y - y) := by
      have : ν⁻¹ y = y + (ν⁻¹ y - y) := by abel
      conv_lhs => rw [this]
      rw [map_add, fix_X F0' hdfix _ ha]
    have e2 : g y - d y = (ν' (d y) - d y) + ν' (ν⁻¹ y - y) := by
      rw [hgapp, e1, map_add]; abel
    rw [e2]
    exact add_mem (nlam_triv hν' _ (hdP y hy)) (nlam_X hν' _ ha)
  have hg1P : ∀ y ∈ perpS (VS D) F0'.X, ((g : (VS D).V →ₗ[D.host.E] (VS D).V) - 1) y ∈ perpS (VS D) F0'.X :=
    fun y hy => by
      rw [LinearMap.sub_apply, Module.End.one_apply]; exact sub_mem (hgP y hy) hy
  have hg1X : ∀ y ∈ F0'.X, ((g : (VS D).V →ₗ[D.host.E] (VS D).V) - 1) y ∈ F0'.X := fun y hy => by
    rw [LinearMap.sub_apply, Module.End.one_apply]; exact sub_mem (hgX y hy) hy
  set TD := indL F0' (d : (VS D).V →ₗ[D.host.E] (VS D).V) hdP hdX with hTD
  have hTD1 : TD - 1 = indL F0' ((g : (VS D).V →ₗ[D.host.E] (VS D).V) - 1) hg1P hg1X := by
    refine LinearMap.ext fun w => ?_
    induction w using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.sub_apply, Module.End.one_apply, hTD, indL_mk, indL_mk, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.eq]
      show (d x - x) - (g x - x) ∈ F0'.X
      have : (d x - x) - (g x - x) = -(g x - d x) := by abel
      rw [this]
      exact neg_mem (hgdX x x.2)
  have hTDnil : (TD - 1) ^ (2 * D.R.rS + 1) = 0 := by
    rw [hTD1, indL_pow]
    exact indL_zero _ _ _ (fun y => by rw [hnil]; rfl)

  have hdpow : ∀ i : ℕ, d ^ i ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ (∀ a, (d ^ i) (F0'.fvec a) = F0'.fvec a) ∧
      Formalism.HermitianLatticesTheory.gmap (d ^ i) Λ₀ = Λ₀ := by
    intro i
    induction i with
    | zero => exact ⟨Subgroup.one_mem _, fun a => rfl, Formalism.L2.SG.Pf.gmap_one_sat _⟩
    | succ i ih =>
      refine ⟨by rw [pow_succ]; exact Subgroup.mul_mem _ ih.1 hd, fun a => ?_, ?_⟩
      · rw [pow_succ, LinearEquiv.mul_apply, hdfix, ih.2.1]
      · rw [pow_succ, Formalism.L2.SG.Pf.gmap_mul_sat, hdg, ih.2.2]
  have hTDpow : ∀ (i : ℕ) (x : perpS (VS D) F0'.X), (TD ^ i) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(d ^ i) x, perp_maps F0' (hdpow i).1 (hdpow i).2.1 _ x.2⟩ := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, hTD, indL_mk, ← hTD, ih]
      rfl
  have hmem : ∀ i : ℕ, ⇑(TD ^ i) ∈ autLz D F0' Λ₀ := fun i =>
    ⟨d ^ i, stabF_of_fix F0' (hdpow i).1 (hdpow i).2.1, (hdpow i).2.2, fun x _ => hTDpow i x⟩
  obtain ⟨i, j, hij, hφ⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨⇑(TD ^ i), hmem i⟩ : autLz D F0' Λ₀))
  have hpow : TD ^ i = TD ^ j := LinearMap.coe_injective (congrArg Subtype.val hφ)
  have hunit : IsUnit TD := by
    have hdiP := perp_maps F0' (Subgroup.inv_mem _ hd) (inv_fix F0' hdfix)
    have hdiX : ∀ y ∈ F0'.X, d⁻¹ y ∈ F0'.X := fun y hy => by rw [fix_X F0' (inv_fix F0' hdfix) y hy]; exact hy
    refine ⟨⟨TD, indL F0' ((d⁻¹ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V) hdiP hdiX,
      ?_, ?_⟩, rfl⟩ <;>
    · refine LinearMap.ext fun w => ?_
      induction w using Submodule.Quotient.induction_on with
      | H x =>
        rw [Module.End.mul_apply, hTD, indL_mk, indL_mk, Module.End.one_apply]
        congr 1
        apply Subtype.ext
        simp [LinearEquiv.coe_inv]
  have hfin : ∃ k, 0 < k ∧ TD ^ k = 1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      have e : TD ^ i * TD ^ (j - i) = TD ^ i * 1 := by rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hpow]
      exact (hunit.pow i).mul_left_cancel e
    · refine ⟨i - j, by omega, ?_⟩
      have e : TD ^ j * TD ^ (i - j) = TD ^ j * 1 := by rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hpow]
      exact (hunit.pow j).mul_left_cancel e
  obtain ⟨k, hk, hk1⟩ := hfin
  have hTD : TD = 1 := unip_fin TD hk hk1 hTDnil
  intro y hy
  have hcy := perp_maps F0' hc hfix y hy
  have e := congrArg (fun A : Module.End D.host.E (WbQ D F0') => A (Submodule.Quotient.mk ⟨c y, hcy⟩)) hTD
  simp only [Module.End.one_apply] at e
  rw [indL_mk, Submodule.Quotient.eq] at e
  have e3 : c' y = (d : (VS D).V →ₗ[D.host.E] (VS D).V) (c y) := by
    rw [hddef]; simp [LinearEquiv.coe_inv]
  have h3 : c' y - c y ∈ F0'.X := by
    have := e
    simp only [Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub] at this
    rw [e3]; exact this
  rw [← neg_sub]
  exact neg_mem h3
end Formalism.L2.SG.Pf.FibreCounting
