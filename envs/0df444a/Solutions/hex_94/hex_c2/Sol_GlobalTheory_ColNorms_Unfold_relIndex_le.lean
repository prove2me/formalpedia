-- Prove2me | solution 1 for GlobalTheory.ColNorms.Unfold.relIndex_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:59.963515+00:00
-- url     : https://prove2.me/submissions/ebf71298-ade7-4f40-8595-0a45a1201f7c

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecondStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
import Definitions.hex_b1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFifth
import Theorems.hex_bf.hex_69.Thm_GlobalTheory_ColNorms_Unfold_relIndex_le_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_10.hex_8c.Thm_GlobalTheory_CongLevel_bvec_mem
import Theorems.hex_44.hex_b4.Thm_GlobalTheory_CongLevel_conj_cong
import Theorems.hex_e9.hex_a3.Thm_GlobalTheory_CongLevel_mem_flagU
import Theorems.hex_17.hex_be.Thm_GlobalTheory_CongLevel_sclLat_le
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_CongLevel_smul_mem_sclLat
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_LastSteps_mem_homS_sclLat
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_TopStep_intAt_div_of_redP
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.Unfold
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.ColNorms.Unfold
theorem _root_.solution (hq : ((Formalism.L2.Col.qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (k₀ rS r t n c : ℕ)
    (h : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (hh : h ∈ stabL E _ (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1)) :
    (Loc.Cbe (LocE.JGsym P (Formalism.L2.Col.qOf P) k₀ rS r t n c) h ⊓ Loc.N1 E n c).relIndex
      (Loc.N1 E n c ⊓ stabL E _ (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1)) ≤
        Formalism.L2.Col.qOf P ^ ((n + c) * (n + c)) := by
  have hfin : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  have hq0 : (Formalism.L2.Col.qOf P : E) ≠ 0 := qOf_ne_zero
  refine (relIndex_le_card _ _ (fun (g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (p : Fin (n + c) × Fin (n + c)) =>
    redP P (g (Pi.single p.2 1) p.1 * (Formalism.L2.Col.qOf P : E) ^
      (LocE.scE n (fun i => i + 1) p.2.1 - LocE.scE n (fun i => i + 1) p.1.1))) fun a ha b hb hab => ?_).trans (le_of_eq ?_)
  · have hm := mul_mem (inv_mem ha) hb
    refine ⟨⟨hm.1.1, ?_⟩, hm.1⟩
    have hd : ((Formalism.L2.Col.qOf P : E)⁻¹ • (b.toLinearMap - a.toLinearMap)) ∈
        homS (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1) (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1) := by
      refine mem_homS_sclLat.2 fun l l' => ?_
      have h1 := mem_homS_sclLat.1 (show a.toLinearMap ∈ homS _ _ from fun y hy => (ha.2 y).2 hy) l l'
      have h2 := mem_homS_sclLat.1 (show b.toLinearMap ∈ homS _ _ from fun y hy => (hb.2 y).2 hy) l l'
      have h3 := intAt_div_of_redP hq (intAt_sub h2 h1) (by
        rw [reduction_sub h2 h1, sub_eq_zero]
        exact (congrFun hab (l, l')).symm)
      convert h3 using 1
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hc0 : ∀ x ∈ LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1, (Formalism.L2.Col.qOf P : E)⁻¹ • ((a⁻¹ * b) x - x) ∈
        LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1 := by
      intro x hx
      refine (ha.2 _).1 ?_
      rw [map_smul, map_sub, show a ((a⁻¹ * b) x) = b x from LinearEquiv.apply_symm_apply _ _]
      exact hd x hx
    have e : (MulAut.conj h⁻¹).toMonoidHom (a⁻¹ * b) = h⁻¹ * (a⁻¹ * b) * h := by simp
    show (MulAut.conj h⁻¹).toMonoidHom (a⁻¹ * b) ∈ LocE.JGsym P (Formalism.L2.Col.qOf P) k₀ rS r t n c
    rw [e]
    have hs := mul_mem (mul_mem (inv_mem hh) hm.2) hh
    have hc := GlobalTheory.CongLevel.conj_cong (Formalism.L2.Col.qOf P) _ _ h hh hc0
    refine ⟨hs, GlobalTheory.CongLevel.mem_flagU (Formalism.L2.Col.qOf P) _ _ _ _ _ (fun s => ?_) (fun s x hx => ?_) (fun s => ?_) _ hs hc⟩
    · exact GlobalTheory.CongLevel.sclLat_le P _ hq0 _ _ _
    · exact GlobalTheory.CongLevel.smul_mem_sclLat P _ hq0 _ _ _ x hx
    · exact GlobalTheory.CongLevel.bvec_mem P _ hq0 _ _ _
  · rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (n + c)), Fintype.card_fin]
    rfl
end GlobalTheory.ColNorms.Unfold
