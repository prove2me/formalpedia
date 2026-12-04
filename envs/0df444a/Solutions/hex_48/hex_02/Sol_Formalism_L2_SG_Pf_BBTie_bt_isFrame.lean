-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:01:48.84053+00:00
-- url     : https://prove2.me/submissions/409f1087-7061-4c98-b153-cfa21d4ce903

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_53.hex_fd.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_last
import Theorems.hex_60.hex_c8.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_unit
import Theorems.hex_81.hex_74.Thm_Formalism_L2_SG_Pf_BBTie_bt_unitri_det
import Theorems.hex_24.hex_77.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_frame_tri
import Theorems.hex_2d.hex_6a.Thm_Formalism_L2_SG_Pf_BBTie_bt_bc_linIndep
import Theorems.hex_46.hex_ae.Thm_Formalism_L2_SG_Pf_BBTie_bt_X_orth
import Theorems.hex_96.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_BBTie_bt_X_orth__81c358c0fb33
import Theorems.hex_0e.hex_a9.Thm_Formalism_L2_SG_Pf_BBTie_bt_X_le_Xplus
import Theorems.hex_30.hex_35.Thm_Formalism_L2_SG_Pf_BBTie_bt_z_mem_Xplus
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_SG_Pf_BBTie_bt_fvec_mem
import Theorems.hex_8c.hex_b0.Thm_Formalism_L2_SG_Pf_BBTie_bt_fvec_X
import Theorems.hex_30.hex_a9.Thm_Formalism_L2_SG_Pf_BBTie_bt_frameAct_sub_X
import Theorems.hex_5e.hex_f3.Thm_Formalism_L2_SG_Pf_BBTie_bt_sat_Xplus
import Theorems.hex_fa.hex_f7.Thm_Formalism_L2_SG_Pf_BBTie_bt_isUnit_sq
import Theorems.hex_7b.hex_5c.Thm_Formalism_L2_SG_Pf_BBTie_bt_frameAct_linIndep
import Theorems.hex_ad.hex_0e.Thm_Formalism_L2_SG_Pf_BBTie_bt_prim
import Theorems.hex_1f.hex_cc.Thm_Formalism_L2_SG_Pf_BBTie_formP_bc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hS : LocSatC D Z) (hD : LocDiffC D Z) (p : PlF D) {T : ℕ}
    (F : FlagG (VS D) D.R.rS (T : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ.FG)
    (hXL : XLam Λ ⟨F, F.z⟩ = XS D F) (hz : F.z ∈ Λ)
    (hprim : ∀ c : D.host.E, c • F.z ∈ Lsub Λ ⟨F, F.z⟩ → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c)
    (sg : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hsg : ∀ a, sg a * sg a = 1) (hsgl : sg (Fin.last D.R.rS) = 1)
    (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)) (h1 : ∀ a b, b < a → ξ a b = 0)
    (h2 : ∀ a, ξ a a = 1) (hli0 : LinearIndependent D.host.E F.fvec) (hT : T ≠ 0) :
    (locH Z p).IsFrame (lattice₂ D Z.M p Λ) D.R.rS
      (fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) (T : (D.s.atP p).Fp) := by
  have hinv := inv_unitri ξ h1 h2
  set W := frameAct F.fvec ξ⁻¹ with hW
  have hWX : ∀ a, W a - F.fvec a ∈ F.X := fun a => bt_frameAct_sub_X F _ hinv.1 hinv.2 a
  have hWp : ∀ a, W a ∈ F.Xplus := fun a => by
    have := Submodule.add_mem _ (bt_X_le_Xplus F (hWX a)) (bt_fvec_mem F a)
    simpa using this
  have hWc : ∀ a : Fin D.R.rS, W a.castSucc ∈ F.X := fun a => by
    have := Submodule.add_mem _ (hWX a.castSucc) (bt_fvec_X F a)
    simpa using this
  have hWl : W (Fin.last D.R.rS) - F.z ∈ F.X := by
    have := hWX (Fin.last D.R.rS); simpa [FlagG.fvec] using this

  have hspan := bt_span_frame_tri Z p hD F sg hsg ξ h1 h2
  have hNΛ : XS D F ⊔ Submodule.span (𝓞 D.host.E) {F.z} ≤ Λ := by
    refine sup_le ?_ ?_
    · rw [← hXL]; exact inf_le_left
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hz
  have hsat := bt_sat_Xplus Λ (⟨F, F.z⟩ : LFlag (VS D) D.R.rS (T : D.host.E)) hz hprim
  rw [hXL] at hsat
  have hliW : LinearIndependent D.host.E W :=
    bt_frameAct_linIndep _ hli0 _ (bt_unitri_det _ hinv.1 hinv.2)
  have hli1 := bt_bc_linIndep p W hliW
  have hu : ∀ a, IsUnit (sg a * frFac Z.δ p a) := fun a => (bt_isUnit_sq (hsg a)).mul (bt_frFac_unit Z p a)
  have hli : LinearIndependent (D.s.atP p).Ep (fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (W a)) := by
    have e : (fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (W a)) =
        (fun a => (hu a).unit) • (fun a => baseChange₂ D p (W a)) := by
      funext a; simp [Units.smul_def]
    rw [e]; exact hli1.units_smul _
  refine ⟨bt_prim Z hS p _ Λ _ hΛ hspan hNΛ hsat hli, ?_, ?_, natCast_mem _ T, ?_⟩
  · intro a b hab
    show LocFacts₂ Z.M p _ _ = 0
    rw [formP_bc]
    have h0 : brS (VS D) (W a) (W b) = 0 := by
      rcases hab with ha | hb
      · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
        exact bt_X_orth' F (hWc a') (hWp b)
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
        exact bt_X_orth F (hWc b') (hWp a)
    rw [h0, map_zero, mul_zero]
  · show LocFacts₂ Z.M p _ _ = _
    rw [formP_bc, hsgl, bt_frFac_last, mul_one, map_one, mul_one, one_mul]
    have e : W (Fin.last D.R.rS) = F.z + (W (Fin.last D.R.rS) - F.z) := by abel
    have hx := hWl
    set x := W (Fin.last D.R.rS) - F.z
    have hb : brS (VS D) (W (Fin.last D.R.rS)) (W (Fin.last D.R.rS)) = -(T : D.host.E) := by
      rw [e]
      simp only [brS, map_add, LinearMap.add_apply]
      rw [bt_X_orth F hx (bt_z_mem_Xplus F), bt_X_orth F hx (bt_X_le_Xplus F hx),
        bt_X_orth' F hx (bt_z_mem_Xplus F), F.z_norm]
      ring
    rw [hb, map_neg, map_natCast, map_natCast]
  · have := (D.s.atP p).char0
    exact_mod_cast hT
end Formalism.L2.SG.Pf.BBTie
