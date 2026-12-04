-- Prove2me | solution 1 for Formalism.IndefR.Fin.latO_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:36:06.891431+00:00
-- url     : https://prove2.me/submissions/83cd3c0d-1762-4713-a00f-f59d31454548

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_92.hex_a8.Thm_Formalism_IndefR_Fin_lsd_infPart_expand
import Theorems.hex_36.hex_eb.Thm_Formalism_IndefR_Fin_latO_isOpen
import Theorems.hex_74.hex_d2.Thm_Formalism_IndefR_Fin_lsd_fst
import Theorems.hex_fa.hex_69.Thm_Formalism_IndefR_Fin_lsd_snd
import Theorems.hex_17.hex_6e.Thm_Formalism_IndefR_Fin_lsd_int_coord
import Theorems.hex_71.hex_f6.Thm_Formalism_IndefR_Fin_lsd_cE_of_inf
import Theorems.hex_f3.hex_06.Thm_Formalism_IndefR_Fin_lsd_fi
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c3.hex_8f.Thm_Formalism_IndefR_Eqv_cont_PhiM
import Theorems.hex_26.hex_a9.Thm_Formalism_IndefR_Fin_PDB_upper
import Theorems.hex_7a.hex_cb.Thm_Formalism_IndefR_Fin_VacEx_fstA_pairA
import Theorems.hex_fd.hex_79.Thm_Formalism_IndefR_Fin_VacEx_isCompact_boxB
import Theorems.hex_84.hex_21.Thm_Formalism_IndefR_Fin_VacEx_le_open_neighbourhood
import Theorems.hex_b2.hex_7e.Thm_Formalism_IndefR_Fin_VacEx_open_neighbourhood_set_eq
import Theorems.hex_4a.hex_e1.Thm_Formalism_IndefR_Fin_VacEx_sndA_pairA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
set_option maxHeartbeats 1600000
open Formalism.IndefR.PHeisFC
namespace Formalism.IndefR.Fin
theorem _root_.solution (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) :
    IsCompact ((latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True :
      AddSubgroup (WO S T)) : Set (WO S T)) := by
  classical
  set Λ := latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True with hΛ
  have hU := latO_isOpen S T ΛS ΛT hΛS hΛT
  rw [← VacEx.open_neighbourhood_set_eq] at hU
  have hUc : IsClosed (VacEx.U0 S T Λ : Set (WO S T)) := AddSubgroup.isClosed_of_isOpen _ hU
  set Z : Set (WO S T) := {w | ∀ i j k, fstA D.host.F (cE D.host.F D.host.E (w i j) k) = 0} with hZdef
  have hZ : IsClosed Z := by
    have : Z = ⋂ i, ⋂ j, ⋂ k, (fun w : WO S T => fstA D.host.F (cE D.host.F D.host.E (w i j) k)) ⁻¹' {0} := by
      ext w; simp [Z]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_singleton.preimage (continuous_fst.comp (Eqv.cont_PhiM T.rank S.rank i j k))
  have hfst : ∀ u ∈ Λ, ∀ i j k, fstA D.host.F (cE D.host.F D.host.E (u i j) k) = 0 := by
    intro u hu i j k
    rw [lsd_fst, lsd_fi S T ΛS ΛT u hu i j, map_zero, Finsupp.zero_apply]
  have hΛeq : (Λ : Set (WO S T)) = (VacEx.U0 S T Λ : Set (WO S T)) ∩ Z := by
    ext w
    constructor
    · intro hw; exact ⟨VacEx.le_open_neighbourhood S T hw, hfst w hw⟩
    · rintro ⟨⟨u, hu, hwu⟩, hz⟩
      have hwu' : w = u := by
        ext i j
        have hi : infPart D (w i j - u i j) = 0 := by
          rw [lsd_infPart_expand]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [map_sub, Pi.sub_apply, map_sub, hz i j k, hfst u hu i j k, sub_self, TensorProduct.zero_tmul]
        exact sub_eq_zero.1 (Fock.DRho.eq_zero_of_parts D _ hi (by simpa using hwu i j))
      rw [hwu']; exact hu
  obtain ⟨c, hc, hup⟩ := PDB.upper (S := S) (T := T) (ΛS := ΛS) (ΛT := ΛT) hΛS hΛT
  obtain ⟨r, hr, hint⟩ := lsd_int_coord (D := D)
  have hrF : (r : D.host.F) ≠ 0 := fun h => hr (FaithfulSMul.algebraMap_injective (𝓞 D.host.F) D.host.F
    (by rw [map_zero]; exact h))
  have hρ : ((c : D.host.F) * (r : D.host.F)) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hc.ne') hrF
  refine IsCompact.of_isClosed_subset ((VacEx.isCompact_boxB (D := D) T.rank S.rank).image
    (continuous_const_smul ((c : D.host.F) * (r : D.host.F))⁻¹)) (hΛeq ▸ hUc.inter hZ) ?_
  intro u hu
  have hcu : c • u ∈ Λ := AddSubgroup.nsmul_mem _ hu c
  have hsmul : ((c : D.host.F) * (r : D.host.F)) • u = (r : D.host.F) • (c • u) := by
    rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  refine ⟨((c : D.host.F) * (r : D.host.F)) • u, ?_, by
    show ((c : D.host.F) * (r : D.host.F))⁻¹ • (((c : D.host.F) * (r : D.host.F)) • u) = u
    rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]⟩
  refine ⟨Eqv.PhiM T.rank S.rank (((c : D.host.F) * (r : D.host.F)) • u), fun i _ j _ k _ => ?_, ?_⟩
  · have hcoord : Eqv.PhiM T.rank S.rank (((c : D.host.F) * (r : D.host.F)) • u) i j k =
        (r : D.host.F) • cE D.host.F D.host.E ((c • u) i j) k := by
      rw [hsmul]
      show cE D.host.F D.host.E ((r : D.host.F) • (c • u) i j) k = _
      rw [← algebraMap_smul (AF D.host.F) (r : D.host.F), map_smul, Pi.smul_apply, algebraMap_smul]
    refine ⟨algebraMap D.host.F (Af D.host.F) (r : D.host.F) * sndA D.host.F (cE D.host.F D.host.E ((c • u) i j) k),
      ?_, ?_⟩
    · rw [lsd_snd]
      exact fun v => hint _ (hup u hu i j).2 k v
    · rw [hcoord, lsd_cE_of_inf _ (lsd_fi S T ΛS ΛT _ hcu i j) k]
      refine Fock.DRho.AF_ext D ?_ ?_
      · rw [VacEx.fstA_pairA, map_smul, VacEx.fstA_pairA, smul_zero]
      · rw [VacEx.sndA_pairA, map_smul, VacEx.sndA_pairA, Algebra.smul_def]
  · ext i j
    show (cE D.host.F D.host.E).symm (cE D.host.F D.host.E ((((c : D.host.F) * (r : D.host.F)) • u) i j)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
end Formalism.IndefR.Fin
