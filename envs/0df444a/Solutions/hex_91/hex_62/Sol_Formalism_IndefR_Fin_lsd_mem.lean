-- Prove2me | solution 1 for Formalism.IndefR.Fin.lsd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:58:26.075517+00:00
-- url     : https://prove2.me/submissions/a5d2f88e-a601-4d78-a268-5bdc891f39c4

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_ff.hex_56.Thm_Formalism_IndefR_Fin_lsd_denF
import Theorems.hex_6b.hex_24.Thm_Formalism_IndefR_Fin_lsd_spanDen
import Theorems.hex_12.hex_b9.Thm_Formalism_IndefR_Fin_lsd_AA_ne
import Theorems.hex_a7.hex_08.Thm_Formalism_IndefR_Fin_lsd_tmul_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b5.hex_c9.Thm_Formalism_IndefR_Fin_jF_gen_mem
import Theorems.hex_3a.hex_d2.Thm_Formalism_IndefR_Fin_jF_tmul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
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
import Theorems.hex_71.hex_ac.Thm_UpperTheory_Reformulated_B_LatticeVariant_lsd_spanDen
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
namespace Formalism.IndefR.Fin
theorem _root_.solution (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) :
    ∃ R : 𝓞 D.host.F, R ≠ 0 ∧ ∀ (i : Fin T.rank) (j : Fin S.rank) (k : Fin (Module.finrank D.host.F D.host.E))
      (α : Af D.host.F), α ∈ intAf D.host.F →
      lsdE S T i j (algebraMap D.host.F (Af D.host.F) (R : D.host.F) * α) (Module.finBasis D.host.F D.host.E k) ∈
        latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := by
  classical
  obtain ⟨c, hc, hc0⟩ := lsd_AA_ne (D := D)
  have hT := hΛT.1.span_eq_top
  have hS := hΛS.1.span_eq_top
  choose dT hdT htT using fun i : Fin T.rank => lsd_spanDen ΛT hT (Pi.single i 1)
  choose dS hdS hsS using fun j : Fin S.rank => lsd_spanDen ΛS hS (fun k => star (S.gram⁻¹ j k))
  have hdT' : ∀ i, (dT i : D.host.E) ≠ 0 := fun i h => hdT i (FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
    (by rw [map_zero]; exact h))
  have hdS' : ∀ j, (dS j : D.host.E) ≠ 0 := fun j h => hdS j (FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
    (by rw [map_zero]; exact h))
  let Dij : Fin T.rank → Fin S.rank → D.host.E := fun i j => c * (dT i : D.host.E) * star (dS j : D.host.E)
  have hD0 : ∀ i j, Dij i j ≠ 0 := fun i j =>
    mul_ne_zero (mul_ne_zero hc0 (hdT' i)) (by rw [Ne, star_eq_zero]; exact hdS' j)
  obtain ⟨R, hR, hRy⟩ := lsd_denF (D := D) (Finset.univ.image fun p : Fin T.rank × Fin S.rank ×
    Fin (Module.finrank D.host.F D.host.E) => Module.finBasis D.host.F D.host.E p.2.2 * (Dij p.1 p.2.1)⁻¹)
  refine ⟨R, hR, fun i j k α hα => ?_⟩
  obtain ⟨y, hy⟩ := hRy _ (Finset.mem_image.2 ⟨(i, j, k), Finset.mem_univ _, rfl⟩)
  have hz : α ⊗ₜ[D.host.F] (y : D.host.E) ∈ intAE D := AddSubgroup.subset_closure ⟨α, hα, y, rfl⟩
  have hmem := jF_gen_mem S T ΛS ΛT hz hc (hsS j) (htT i)

  have hsum : ∀ j', ∑ k', star (((dS j : D.host.E) • fun k => star (S.gram⁻¹ j k)) k') * S.gram k' j' =
      if j' = j then star (dS j : D.host.E) else 0 := by
    intro j'
    have hinv : (S.gram⁻¹ * S.gram) j j' = if j = j' then 1 else 0 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Formalism.L2.Theta.gram_det_ne S)), Matrix.one_apply]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star]
    rw [show ∑ k', star (dS j : D.host.E) * S.gram⁻¹ j k' * S.gram k' j' =
      star (dS j : D.host.E) * (S.gram⁻¹ * S.gram) j j' by rw [Matrix.mul_apply, Finset.mul_sum]; simp only [mul_assoc],
      hinv]
    by_cases h : j' = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  convert hmem using 1
  ext i' j'
  simp only [lsdE, Matrix.of_apply]
  rw [hsum j']
  have ht : ((dT i : D.host.E) • (Pi.single i 1 : Fin T.rank → D.host.E)) i' = if i' = i then (dT i : D.host.E) else 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  rw [ht]
  by_cases hi : i' = i
  · by_cases hj : j' = j
    · subst hi; subst hj
      rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, jF_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [show (y : D.host.E) * (c * (dT i' : D.host.E) * star (dS j' : D.host.E)) =
        algebraMap D.host.F D.host.E (R : D.host.F) * Module.finBasis D.host.F D.host.E k by
          have hD := hD0 i' j'
          have hy' : algebraMap D.host.F D.host.E (R : D.host.F) * (Module.finBasis D.host.F D.host.E k *
              (c * (dT i' : D.host.E) * star (dS j' : D.host.E))⁻¹) = y := hy
          have h1 := hdT' i'
          have h2 : star (dS j' : D.host.E) ≠ 0 := by rw [Ne, star_eq_zero]; exact hdS' j'
          rw [← hy']; field_simp]
      exact lsd_tmul_eq _ _ _
    · rw [if_neg (fun h => hj h.2), if_neg hj, mul_zero, TensorProduct.tmul_zero, mul_zero]
  · rw [if_neg (fun h => hi h.1), if_neg hi, mul_zero, zero_mul, TensorProduct.tmul_zero, mul_zero]
end Formalism.IndefR.Fin
