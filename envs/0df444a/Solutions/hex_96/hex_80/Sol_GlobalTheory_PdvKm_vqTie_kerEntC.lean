-- Prove2me | solution 1 for GlobalTheory.PdvKm.vqTie_kerEntC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:40.591488+00:00
-- url     : https://prove2.me/submissions/e4b0fb13-3f87-4aab-a30b-f66bf84d73e8

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_78.hex_02.Thm_GlobalTheory_PdvKm_sSharp_indep
import Theorems.hex_df.hex_f4.Thm_GlobalTheory_PdvKm_sDiv_indep
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_PdvKm_clause1
import Theorems.hex_42.hex_c6.Thm_GlobalTheory_PdvKm_natW_succ
import Theorems.hex_54.hex_0e.Thm_GlobalTheory_PdvKm_VV_eq_WtPol
import Theorems.hex_6e.hex_2a.Thm_GlobalTheory_PdvKm_prod_zpow_split
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_PdvKm_evFr_map
import Theorems.hex_6e.hex_70.Thm_GlobalTheory_PdvKm_range_evC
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
import Theorems.hex_55.hex_3d.Thm_Formalism_L2_Ker_eval_frDet
import Theorems.hex_7b.hex_52.Thm_Formalism_L2_Ker_map_frDet
import Theorems.hex_5d.hex_15.Thm_Formalism_L2_Ker_vv_in_weight
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Y cX}
namespace GlobalTheory.PdvKm
theorem _root_.solution (hD : WtDiv) (t : KerEntTied ex) (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (hK : KerEntHyp P t.O B Y ex.tw)
    (he : t.ent = kerEntC P t.O B hK) : t.VQTie (lam (antitone_kernelChain_nuT D)) (shh D) := by
  intro u μ i hi c
  rw [he]
  show Set.range (evC t.O u μ i) = _
  rw [range_evC]
  haveI hLL : Infinite D.what₂.LL := Infinite.of_injective (fun n : ℕ => (n : D.what₂.LL)) (fun a b h => by
    have := congrArg D.what₂.embLL h; simp only [map_natCast] at this; exact_mod_cast this)
  have hne : ∀ y τ, ((t.O u μ).frm i y τ).det ≠ 0 := fun y τ => by
    rw [← (t.O u μ).frm_de i hi y τ]; exact (D.chTw u μ).de_ne i y τ
  rcases i with _ | j
  · have h0 : 0 < D.R.m := by have := D.R.two_le_m; omega
    have hk : ∀ τ r, nn D u 0 τ ≤ nuT D u 0 τ r := fun τ r => by
      have := clause1 (antitone_kernelChain_nuT D) u 0 h0 τ r; omega
    have hfun : ∀ (P0 : Formalism.L2.DIV.Pol D.what₂.LL D.what₂.Tau (D.R.N 0))
        (h : P0 * ∏ τ, frDet D.what₂.LL (D.R.N 0) τ ^ nn D u 0 τ ∈ polV D u 0),
        evP t.O u μ 0 ⟨_, h⟩ = evG ((t.O u μ).frm 0) (shh D u 0) D.what₂.embLL P0 := by
      intro P0 h
      funext y
      have hsh : ∀ τ, shh D u 0 τ = (nn D u 0 τ : ℤ) - (D.chTw u μ).sSharp 0 τ := fun τ => by
        simp only [shh, ↓reduceIte]
        rw [sSharp_indep u D.what₂.mu0 μ 0 h0 τ]
      show (∏ τ, ((D.chTw u μ).de 0 y τ) ^ (-((D.chTw u μ).sSharp 0 τ))) *
          GL3Theta.evFr D (MvPolynomial.map D.what₂.embLL (P0 * ∏ τ, frDet D.what₂.LL (D.R.N 0) τ ^ nn D u 0 τ)) ((t.O u μ).frm 0 y) =
        (∏ τ, ((t.O u μ).frm 0 y τ).det ^ shh D u 0 τ) *
          MvPolynomial.eval₂ D.what₂.embLL (fun k => (t.O u μ).frm 0 y k.1 k.2.1 k.2.2) P0
      simp only [hsh, (t.O u μ).frm_de 0 hi y]
      rw [prod_zpow_split _ (hne y) _ (nn D u 0), GL3Theta.evFr, map_mul, map_prod, map_mul, map_prod]
      simp only [map_pow, map_frDet, eval_frDet, ← MvPolynomial.eval_map]
      have hm : ∀ τ, (Matrix.of fun α k => (t.O u μ).frm 0 y τ α k) = (t.O u μ).frm 0 y τ := fun τ => rfl
      simp only [hm]
      ring
    ext f
    constructor
    · rintro ⟨⟨Q, hQ⟩, rfl⟩
      have hQ' : Q ∈ WtPol D.what₂.LL (nuT D u 0) := hQ
      obtain ⟨P0, hP0, rfl⟩ := hD D.what₂.LL D.what₂.Tau (D.R.N 0) (nuT D u 0) (nn D u 0) hk Q hQ'
      rw [Set.mem_setOf_eq]
      refine ⟨P0, ?_, hfun P0 hQ⟩
      rw [VV_eq_WtPol]
      have e : (fun τ r => (lam (antitone_kernelChain_nuT D) u 0 τ).natW r) = fun τ r => nuT D u 0 τ r - nn D u 0 τ := by
        funext τ r; have := clause1 (antitone_kernelChain_nuT D) u 0 h0 τ r; omega
      rw [e]; exact hP0
    · rintro ⟨P0, hP0, rfl⟩
      have hW := vv_in_weight D.what₂.LL D.what₂.Tau (D.R.N 0) (lam (antitone_kernelChain_nuT D) u 0) (nn D u 0) P0 hP0
      have e : (fun τ r => (lam (antitone_kernelChain_nuT D) u 0 τ).natW r + nn D u 0 τ) = nuT D u 0 :=
        funext fun τ => funext fun r => clause1 (antitone_kernelChain_nuT D) u 0 h0 τ r
      rw [e] at hW
      exact ⟨⟨_, hW⟩, hfun P0 hW⟩
  · have hj : j < D.R.m := hi
    have hfun : ∀ (Q : Formalism.L2.DIV.Pol D.what₂.LL D.what₂.Tau (D.R.N (j + 1))) (h : Q ∈ polV D u (j + 1)),
        evP t.O u μ (j + 1) ⟨Q, h⟩ = evG ((t.O u μ).frm (j + 1)) (shh D u (j + 1)) D.what₂.embLL Q := by
      intro Q h
      funext y
      have hsh : ∀ τ, shh D u (j + 1) τ = -((D.chTw u μ).sDiv j τ) := fun τ => by
        simp only [shh, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        rw [sDiv_indep u D.what₂.mu0 μ j hj τ]
      show (∏ τ, ((D.chTw u μ).de (j + 1) y τ) ^ (-((D.chTw u μ).sDiv j τ))) *
          GL3Theta.evFr D (MvPolynomial.map D.what₂.embLL Q) ((t.O u μ).frm (j + 1) y) =
        (∏ τ, ((t.O u μ).frm (j + 1) y τ).det ^ shh D u (j + 1) τ) *
          MvPolynomial.eval₂ D.what₂.embLL (fun k => (t.O u μ).frm (j + 1) y k.1 k.2.1 k.2.2) Q
      simp only [hsh, (t.O u μ).frm_de (j + 1) hi y, evFr_map]
    have hVV : Formalism.L2.DIV.VV D.what₂.LL (lam (antitone_kernelChain_nuT D) u (j + 1)) = polV D u (j + 1) := by
      rw [VV_eq_WtPol]
      have e : (fun τ r => (lam (antitone_kernelChain_nuT D) u (j + 1) τ).natW r) = extNu (D.R.N (j + 1)) (nuT D u j) :=
        funext fun τ => funext fun r => natW_succ (antitone_kernelChain_nuT D) u j hj τ r
      rw [e]; rfl
    ext f
    constructor
    · rintro ⟨⟨Q, hQ⟩, rfl⟩
      rw [Set.mem_setOf_eq]
      exact ⟨Q, hVV ▸ hQ, hfun Q hQ⟩
    · rintro ⟨Q, hQ, rfl⟩
      have hQ' : Q ∈ polV D u (j + 1) := hVV ▸ hQ
      exact ⟨⟨Q, hQ'⟩, hfun Q hQ'⟩
end GlobalTheory.PdvKm
