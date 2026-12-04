-- Prove2me | solution 1 for Formalism.L2.AlgTh.taylor_jet_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:34:50.553676+00:00
-- url     : https://prove2.me/submissions/d624bd7a-9753-40e4-b5e0-8d10f37256f8

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Theorems.hex_66.hex_65.Thm_Formalism_L2_AlgTh_KerJet_perm_of_cnt
import Theorems.hex_76.hex_e2.Thm_Formalism_L2_AlgTh_KerJet_card_cnt
import Theorems.hex_46.hex_56.Thm_Formalism_L2_AlgTh_flat_single
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c1.hex_30.Thm_Formalism_L2_Th1_H_cntVec_apply
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (taylorMv cntVec cntVec_apply taylorMv_coeff)
open Formalism.L2.Ker (DVar VCx coordX derivAt0)
open Formalism.DworkPowerSeriesWeights (mfact)
open KerJet
namespace Formalism.L2.AlgTh
theorem _root_.solution : TaylorJet := by
  intro T _ _ a b G hG m
  set K := Multiset.card m.toMultiset with hKdef
  set l := m.toMultiset.toList with hldef
  have hl : l.length = K := by simp [hldef, hKdef]
  let g0 : Fin K → DVar T a b := fun i => l.get ⟨i, by simp [hl]⟩
  have hof : List.ofFn g0 = l := by
    refine List.ext_get (by simp [hl]) fun i h1 h2 => ?_
    simp [g0]
  have hg0 : cntVec g0 = m := by
    ext i
    have h1 : (Finset.univ.filter fun j => g0 j = i).card = Multiset.count i ((Finset.univ : Finset (Fin K)).val.map g0) := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun x _ => eq_comm
    rw [cntVec_apply, h1, Fin.univ_val_map, hof, hldef, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hdeg : m.degree = K := by
    rw [Finsupp.degree_eq_sum, hKdef, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  have hGc : ContDiff ℂ ⊤ G := hG.contDiff
  let L : (DVar T a b → ℂ) →L[ℂ] VCx T a b := ((flat T a b).toContinuousLinearEquiv : (DVar T a b → ℂ) →L[ℂ] VCx T a b)
  have hFL : (fun z => G (flat T a b z)) = G ∘ L := rfl
  have hterm : ∀ f : Fin K → DVar T a b, cntVec f = m →
      iteratedFDeriv ℂ K (fun z => G (flat T a b z)) 0 (fun j => Pi.single (f j) (1 : ℂ)) = derivAt0 G m := by
    intro f hf
    obtain ⟨σ, hσ⟩ := perm_of_cnt f g0 (hf.trans hg0.symm)
    rw [hFL, L.iteratedFDeriv_comp_right hGc 0 (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hv : (fun j => L (Pi.single (f j) (1 : ℂ))) = (fun i => coordX (g0 i)) ∘ σ := by
      funext j
      simp only [Function.comp_apply]
      rw [← hσ]
      exact flat_single T a b _
    rw [map_zero, hv, (hGc.contDiffAt).iteratedFDeriv_comp_perm]
    rfl
  rw [taylorMv_coeff _ K m hdeg, Finset.sum_congr rfl fun f hf => hterm f (Finset.mem_filter.1 hf).2,
    Finset.sum_const, nsmul_eq_mul]
  have hc := card_cnt g0
  rw [hg0] at hc
  have hmf : mfact m = ∏ i, (m i).factorial := Finsupp.prod_fintype _ _ (fun _ => rfl)
  rw [← hmf] at hc
  have hc' : (((Finset.univ.filter fun f : Fin K → DVar T a b => cntVec f = m).card : ℕ) : ℂ) * (mfact m : ℂ) =
      (K.factorial : ℂ) := by exact_mod_cast hc
  have hK0 : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  calc _ = ((K.factorial : ℂ))⁻¹ * ((((Finset.univ.filter fun f : Fin K → DVar T a b => cntVec f = m).card : ℕ) : ℂ) *
        (mfact m : ℂ)) * derivAt0 G m := by ring
    _ = _ := by rw [hc', inv_mul_cancel₀ hK0, one_mul]
end Formalism.L2.AlgTh
