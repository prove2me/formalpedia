-- Prove2me | solution 1 for GlobalTheory.SSRank.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:07.110088+00:00
-- url     : https://prove2.me/submissions/86d23366-8509-4bb3-a4a4-8ba6c1396ebc

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_a5.hex_25.Thm_GlobalTheory_SSRank_bn_gen
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_SSRank_cpL_nil
import Theorems.hex_8e.hex_a2.Thm_GlobalTheory_SSRank_cpL_cons
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_SSRank_cpL_perm
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_SSRank_cp_sumRep
import Theorems.hex_de.hex_41.Thm_GlobalTheory_SSRank_cpL_deg
import Theorems.hex_76.hex_37.Thm_GlobalTheory_SSRank_ss_sumRep
import Theorems.hex_c7.hex_b0.Thm_GlobalTheory_SSRank_exists_summand
import Theorems.hex_28.hex_63.Thm_GlobalTheory_SSRank_iso_of_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution : ∀ (L L' : List (Σ m : ℕ, Γ →* GL (Fin m) K)),
    (∀ p ∈ L, 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤) → (∀ p ∈ L', 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤) →
    (∀ g, cpL L g = cpL L' g) → (L.map Sigma.fst).Perm (L'.map Sigma.fst)
  | [], [], _, _, _ => List.Perm.refl _
  | [], q :: t, _, hL', h => by
    exfalso
    have h1 := (cpL_deg (q :: t) 1).2
    rw [← h 1, cpL_nil, natDegree_one] at h1
    have hq := (hL' q (by simp)).1
    simp only [List.map_cons, List.sum_cons] at h1
    omega
  | p :: L, L', hL, hL', h => by
    have hp := hL p (by simp)
    have hss := ss_sumRep (p :: L) (fun r hr => (hL r hr).2)
    have hss' := ss_sumRep L' (fun r hr => (hL' r hr).2)
    have hcp : ∀ g, ((sumRep (p :: L)).ρ g).charpoly = ((sumRep L').ρ g).charpoly := fun g => by
      rw [cp_sumRep, cp_sumRep, h g]
    have hBN := bn_gen (sumRep (p :: L)).ρ (sumRep L').ρ hss hss' hcp
    refine hBN.elim fun e he => ?_
    let F : (Fin p.1 → K) →ₗ[K] (sumRep L').V :=
      e.toLinearMap ∘ₗ LinearMap.inl K (Fin p.1 → K) (sumRep L).V
    have hF : Function.Injective F := e.injective.comp LinearMap.inl_injective
    have hint : ∀ g v, F (glRep p.2 g v) = (sumRep L').ρ g (F v) := by
      intro g v
      have h0 : (sumRep (p :: L)).ρ g ((v, 0) : (Fin p.1 → K) × (sumRep L).V) =
          ((glRep p.2 g v, 0) : (Fin p.1 → K) × (sumRep L).V) := by
        show ((glRep p.2 g).prodMap ((sumRep L).ρ g)) (v, 0) = _
        rw [LinearMap.prodMap_apply, map_zero]
      have h3 := LinearMap.congr_fun (he g) ((v, 0) : (Fin p.1 → K) × (sumRep L).V)
      change e ((sumRep (p :: L)).ρ g (v, 0)) = (sumRep L').ρ g (e (v, 0)) at h3
      exact (congrArg (fun x => e x) h0).symm.trans h3
    have hS := exists_summand p hp.2 L' F hF hint
    refine hS.elim fun q hq => ?_
    refine hq.2.elim fun φ hφ => ?_
    have hI := iso_of_inj p q hp.2 (hL' q hq.1).2 φ hφ.1 hφ.2
    have hsplit := List.append_of_mem hq.1
    refine hsplit.elim fun s hs => hs.elim fun t hst => ?_
    subst hst
    have hperm : (s ++ q :: t).Perm (q :: (s ++ t)) := List.perm_middle
    have hcut : ∀ g, cpL L g = cpL (s ++ t) g := by
      intro g
      have h1 := h g
      rw [cpL_cons, cpL_perm hperm, cpL_cons, hI.2 g] at h1
      exact mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero h1
    have ih := solution L (s ++ t) (fun r hr => hL r (by simp [hr]))
      (fun r hr => hL' r (by simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto)) hcut
    have h4 : ((p :: L).map Sigma.fst).Perm ((q :: (s ++ t)).map Sigma.fst) := by
      simp only [List.map_cons]
      rw [hI.1]
      exact ih.cons _
    exact h4.trans (hperm.symm.map _)
end GlobalTheory.SSRank
