-- Prove2me | solution 1 for Formalism.L2.Col.DetChrL.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:46:44.799497+00:00
-- url     : https://prove2.me/submissions/967d5214-48c2-447f-8c06-a290331ffe16

import Mathlib
import Definitions.hex_b5.hex_f6.Def_Formalism_LocalToGlobal_Columns_DetChrLeaves
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Theorems.hex_c1.hex_6c.Thm_Formalism_L2_Col_DetChrL_trivialTuple_coe
import Theorems.hex_c6.hex_6d.Thm_Formalism_L2_Col_DetChrL_twistPrimes_trivialTuple_empty
import Theorems.hex_3b.hex_71.Thm_Formalism_L2_Col_DetChrL_conjP_vGs
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e0.hex_85.Thm_Formalism_L2_Col_ChainCounts_rowSG_eq_of_QE
import Theorems.hex_90.hex_a9.Thm_Formalism_L2_Col_ChainCounts_unifG_of
import Theorems.hex_af.hex_55.Thm_Formalism_L2_Col_Deco_Ok_hasLift
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
import Theorems.hex_fd.hex_62.Thm_Formalism_L2_Col_HeckeExHost_conjP_under
import Theorems.hex_4b.hex_d2.Thm_Formalism_L2_Col_twistPrimes_trivialTuple_empty
import Theorems.hex_b1.hex_1a.Thm_Formalism_L2_DIV_detTw_of_det
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8f.hex_f8.Thm_Formalism_L2_Ker_frame_det_unit_almost_all_primes
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrL
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col.DetChrL
theorem _root_.solution (h1 : HilbertNinetyDeterminant) (h3 : DetAtP) (h2 : CharFactor) {Ch : Chars X Pr R.m}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
    {cst : LocCst X (rowSG Pr sel (mu0 X.F X.E X.K S))} {Dc : DetChr X R.m} {hc : Formalism.BasicNotions.CMData X.F X.E}
    (hX : X.Ok) (hPr : Pr.Ok) (hsel : ∀ v, (sel v).asIdeal.under (𝓞 X.F) = v.asIdeal)
    (hLoc : Dc.Loc Ch sel (mu0 X.F X.E X.K S) cst hc.sig) {i : ℕ} (hi : i < R.m) {N : ℕ} [NeZero N]
    {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (p : DecoSet X.E N ST Pr.vGs)
    (hdec : decoOf ST Pr.vGs (ptOf hc N ST Pr.vGs p : GL (Fin N) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) = p) :
    (((detTw hc.sig (Dc.muAt i) (ptOf hc N ST Pr.vGs p : GL (Fin N) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)))⁻¹ : X.Kˣ) : X.K) =
      muInvDet sel (rowSG Pr sel (mu0 X.F X.E X.K S)) (mUof Ch (mu0 X.F X.E X.K S) i) (muAt Ch sel (mu0 X.F X.E X.K S) cst i) p.1.N
        (frsD sel (mu0 X.F X.E X.K S) p) := by
  set mu := mu0 X.F X.E X.K S with hmu
  set SB := rowSG Pr sel mu with hSBdef
  set ξ : Chr X.F X.E X.K := Dc.muAt i * (mu : Chr X.F X.E X.K) with hξdef
  have hξ' : ξ = Dc.muAt i := by rw [hξdef, hmu, trivialTuple_coe, mul_one]
  set g : GL (Fin N) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F) := (ptOf hc N ST Pr.vGs p : GL (Fin N) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) with hgdef
  have hg : g ∈ UAd hc N := (ptOf hc N ST Pr.vGs p).2
  obtain ⟨x, hx⟩ := h1 X.F X.E hc N g hg
  have htriv : (h90 hc.sig).ker ≤ ξ.ker := hLoc.trivF i hi
  have hdet : detTw hc.sig (Dc.muAt i) g = ξ x := by
    rw [← hξ']
    exact Formalism.L2.DIV.detTw_of_det hc.sig ξ htriv g x hx
  have hSB : SB = Pr.vGs := ChainCounts.rowSG_eq_of_QE sel mu (twistPrimes_trivialTuple_empty sel S)
  obtain ⟨hfr, hunitL, hcongL⟩ := h3 X.F X.E hc N ST Pr.vGs g hg
  rw [hdec] at hfr hunitL hcongL

  have hframe : ∀ P : HeightOneSpectrum (𝓞 X.E), ∀ z, frameAt P p.1.N z ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal p.1.N ↔ z ∈ stdAt X.E N P := by
    intro P
    obtain ⟨f, hf⟩ := hfr P
    exact Classical.epsilon_spec (p := fun f : Sp X.E N ≃ₗ[X.E] Sp X.E N => ∀ z, f z ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal p.1.N ↔ z ∈ stdAt X.E N P) ⟨f, hf⟩
  have hfrs : ∀ (P : HeightOneSpectrum (𝓞 X.E)) (h : P ∈ SB), ∃ hw : P ∈ Pr.vGs, frsD sel mu p ⟨P, h⟩ = p.1.liftFr ⟨P, hw⟩ := by
    intro P h
    have hw : P ∈ Pr.vGs := hSB ▸ h
    exact ⟨hw, by unfold frsD; rw [dif_pos hw]⟩
  have hlift : ∀ w : Pr.vGs, ∀ z, p.1.liftFr w z ∈ Formalism.HermitianLatticesTheory.localization₂ w.1.asIdeal p.1.N ↔ z ∈ stdAt X.E N w.1 :=
    fun w => (Deco.liftFr_spec (p.2.hasLift w)).1

  let a : HeightOneSpectrum (𝓞 X.E) → X.Eˣ := fun P =>
    if h : P ∈ SB then LinearEquiv.det (frsD sel mu p ⟨P, h⟩) else LinearEquiv.det (frameAt P p.1.N)
  have haS : ∀ (P : HeightOneSpectrum (𝓞 X.E)) (h : P ∈ SB), a P = LinearEquiv.det (frsD sel mu p ⟨P, h⟩) :=
    fun P h => dif_pos h
  have haN : ∀ P : HeightOneSpectrum (𝓞 X.E), P ∉ SB → a P = LinearEquiv.det (frameAt P p.1.N) := fun P h => dif_neg h
  have hunit : ∀ P : HeightOneSpectrum (𝓞 X.E), UnitAtI P (h90 hc.sig x * (ratId X.F X.E (a P))⁻¹) := by
    intro P
    rw [hx]
    by_cases h : P ∈ SB
    · obtain ⟨hw, he⟩ := hfrs P h
      rw [haS P h, he]
      exact hunitL P _ (hlift ⟨P, hw⟩)
    · rw [haN P h]
      exact hunitL P _ (hframe P)
  have hcong : ∀ P ∈ SB, CongOneAtI P ((h90 hc.sig x * (ratId X.F X.E (a P))⁻¹ : (AfE X.F X.E)ˣ) : AfE X.F X.E) := by
    intro P h
    rw [hx]
    obtain ⟨hw, he⟩ := hfrs P h
    rw [haS P h, he]
    exact hcongL ⟨P, hw⟩

  have hfin : {P : HeightOneSpectrum (𝓞 X.E) | ordE P (a P : X.E) ≠ 0}.Finite := by
    have hF := frame_det_unit_almost_all_primes (E := X.E) N p.1.N ⟨p.2.lat, p.2.uni⟩
    refine (hF.union (SB : Set (HeightOneSpectrum (𝓞 X.E))).toFinite).subset ?_
    intro P hP
    by_cases h : P ∈ SB
    · exact Or.inr h
    · left
      show ordDet P p.1.N ≠ 0
      have := hP
      simp only [Set.mem_ofPred_eq] at this
      rw [haN P h] at this
      exact this

  let k : HeightOneSpectrum (𝓞 X.E) → X.Kˣ := fun P =>
    if h : P ∈ SB then Classical.choose (hLoc.atq_ex i hi ⟨P, h⟩) else 1
  have hk : ∀ P (h : P ∈ SB), IsQValC ξ P (k P) := by
    intro P h
    show IsQValC ξ P (if h : P ∈ SB then Classical.choose (hLoc.atq_ex i hi ⟨P, h⟩) else 1)
    rw [dif_pos h]
    exact Classical.choose_spec (hLoc.atq_ex i hi ⟨P, h⟩)
  let χ : ∀ P : HeightOneSpectrum (𝓞 X.E), (𝓞 X.E ⧸ P.asIdeal)ˣ →* X.Kˣ := fun P =>
    if P ∈ Pr.vGs then (chiP Ch P i)⁻¹ else resChar (mu : Chr X.F X.E X.K) P

  have hsplit : ∀ P ∈ SB, ∃ P' : HeightOneSpectrum (𝓞 X.E), P' ≠ P ∧ P'.asIdeal.under (𝓞 X.F) = P.asIdeal.under (𝓞 X.F) ∧ P' ∉ SB := by
    intro P h
    have hw : P ∈ Pr.vGs := hSB ▸ h
    obtain ⟨hne, hnot⟩ := conjP_vGs hX hPr hw
    refine ⟨HeckeExHost.conjPrime₂ P, hne, ?_, by rw [hSB]; exact hnot⟩
    exact congrArg HeightOneSpectrum.asIdeal (HeckeExHost.conjP_under hX P)
  have hfac := h2 X.F X.E X.K hc ξ SB sel (fun P => (mUof Ch mu i P)⁻¹) χ k a x hsel hsplit
    (fun P h => ChainCounts.unifG_of hX hPr P (hSB ▸ h)) htriv (hLoc.unr i hi) (fun P h => hLoc.unif i hi P h)
    (fun P h v hv => hLoc.tame i hi P h v hv) (fun P h => hLoc.res i hi ⟨P, h⟩) hk hfin hunit hcong
  rw [hdet, hfac]
  unfold muInvDet muOff
  congr 1
  · refine finprod_congr fun v => ?_
    split_ifs with hv
    · rfl
    · have hsv : sel v ∉ SB := fun h => hv ⟨sel v, h, hsel v⟩
      rw [inv_inv, haN (sel v) hsv]
      rfl
  · rw [← Finset.prod_coe_sort SB]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [haS P.1 P.2]
    have hq := hLoc.atq i hi P (k P.1) (hk P.1 P.2)
    unfold muAt
    rw [hq]
    congr 1
    change ((if P.1 ∈ Pr.vGs then (chiP Ch P.1 i)⁻¹ else resChar (mu : Chr X.F X.E X.K) P.1) : (𝓞 X.E ⧸ P.1.asIdeal)ˣ →* X.Kˣ)⁻¹ = _
    split_ifs <;> simp [hmu]
end Formalism.L2.Col.DetChrL
