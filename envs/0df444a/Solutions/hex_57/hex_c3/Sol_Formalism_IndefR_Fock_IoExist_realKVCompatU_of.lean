-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.realKVCompatU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:30.837505+00:00
-- url     : https://prove2.me/submissions/d7428646-87e2-433e-b5b0-9bdc08b4d255

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_39.hex_b2.Thm_Formalism_IndefR_Fock_IoExist_delta_ne_zero
import Theorems.hex_3c.hex_8c.Thm_Formalism_IndefR_Fock_IoExist_block_diagonal_of_blocks_eq
import Theorems.hex_bb.hex_4a.Thm_Formalism_IndefR_Fock_IoExist_first_diagonal_block_unitary
import Theorems.hex_0b.hex_9a.Thm_Formalism_IndefR_Fock_IoExist_second_diagonal_block_unitary
import Theorems.hex_e2.hex_c9.Thm_Formalism_IndefR_Fock_IoExist_extendOne_one
import Theorems.hex_85.hex_98.Thm_Formalism_IndefR_Fock_IoExist_symmetricScalarBlockMatrix_one_zero
import Theorems.hex_ee.hex_d4.Thm_Formalism_IndefR_Fock_IoExist_kAt_self
import Theorems.hex_8a.hex_95.Thm_Formalism_IndefR_Fock_IoExist_kAt_ne
import Theorems.hex_ad.hex_3b.Thm_Formalism_IndefR_Fock_IoExist_kAt_props
import Theorems.hex_ba.hex_78.Thm_Formalism_IndefR_Fock_IoExist_hOf_unitary
import Theorems.hex_02.hex_30.Thm_Formalism_IndefR_Fock_IoExist_isInfEl_hOf
import Theorems.hex_9d.hex_86.Thm_Formalism_IndefR_Fock_IoExist_isInfEl_one
import Theorems.hex_9b.hex_8e.Thm_Formalism_IndefR_Fock_IoExist_isInfEl_atTau
import Theorems.hex_a6.hex_0f.Thm_Formalism_IndefR_Fock_IoExist_isUnit_fr
import Theorems.hex_ac.hex_24.Thm_Formalism_IndefR_Fock_IoExist_cart_isCartanInv
import Theorems.hex_d6.hex_eb.Thm_Formalism_IndefR_Fock_IoExist_onb_props
import Theorems.hex_05.hex_18.Thm_Formalism_IndefR_Fock_IoExist_frk_unitary
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (hFE : FockEquivOfReal D) (hIo : IoPiExists D) (hLine : LineAtExists D)
    {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {αV αW : D.what₂.Tau → ℚ} (M : DSModel W S') (c : CoefA V)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (ap am : D.what₂.Tau → ℕ → ℕ) (Δ : PolF D W.rank V.rank)
    (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hV : ∀ τ, (gramAt D V τ).PosDef) (ha : 2 * a = (V.rank : ℤ))
    (hW : Odd W.rank) (hBV : ∀ τ, (BV τ)ᴴ * gramAt D V τ * BV τ = 1) (hc : c.Is)
    (hαV : ∀ τ, αV τ = -(e τ : ℚ)) (hαW : ∀ τ, αW τ = -(e τ : ℚ) - 1 / 2)
    (hM : ∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) V.rank (αV τ) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)))
    (hcw : CoefLowWt θ V BV c (nuDelta V.rank W.rank p e ap am))
    (hΔ : Δ = delta p (fun τ => W.rank - p τ) ap am) :
    RealKVCompatU ψ θ V W αV αW M c BV Δ := by
  subst hΔ
  have hM' : ∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) V.rank (-(e τ : ℚ)) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)) := by
    intro τ; rw [← hαV τ]; exact hM τ
  have hp : ∀ τ, p τ ≤ W.rank := fun τ => (hM τ).2.1
  refine ⟨delta_ne_zero p ap am hp (fun τ => (hM τ).2.2.1) (fun τ => (hM τ).2.2.2.1)
    (fun τ => (hM τ).2.2.2.2.2.2.1), ?_⟩
  obtain ⟨io, h1, h2, h3⟩ := hIo θ V W M c BV p a e ap am hθ hV ha hW hBV hc hM' hcw
  refine ⟨io, fun χV χW hχV hχW ω hω f hf _ hvac => ⟨?_, ?_, h3⟩⟩
  · have hB : ∀ τ, IsUnit (BV τ).det := fun τ => Matrix.isUnit_det_of_left_inverse (hBV τ)
    have hT : ∀ τ, IsUnit (onb M τ).det := fun τ => by
      unfold onb; exact Matrix.isUnit_nonsing_inv_det_iff.mpr (isUnit_fr M τ)
    have hF := hFE hLine ψ θ V W χV χW ω (fun _ => 1) (cart M) BV (onb M) p a e hψ hω.real hθ hω.datum ha hp hW hV
      (fun τ => by rw [← hαV τ]; exact hχV τ) (fun τ => by rw [← hαW τ]; exact hχW τ)
      (fun τ => ⟨by rw [Matrix.mul_one], by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one],
        by rw [Matrix.mul_one]; exact hV τ⟩)
      (fun τ => cart_isCartanInv M τ) (fun τ => ⟨hBV τ, Matrix.one_mul _⟩) (fun τ => onb_props M p τ (hM τ).1)
    intro u hu x w
    rw [h1 u hu x w]
    have e1 : ∀ τ, blockDiagonalOfBlocks p (fun _ => 1) (fun _ => 1) τ = (1 : Matrix (Fin W.rank) (Fin W.rank) ℂ) := fun τ => by
      have := block_diagonal_of_blocks_eq p (fun _ => (1 : Matrix (Fin W.rank) (Fin W.rank) ℂ))
        (fun τ => by rw [Matrix.one_mul, Matrix.mul_one]) τ
      rwa [extendOne_one p hp, symmetricScalarBlockMatrix_one_zero p] at this
    refine hF (fun _ => 1) (fun _ => 1) (hOf θ V BV u) (fun _ => one_mem _) (fun _ => one_mem _)
      (hOf_unitary hθ V hV BV hBV u) u 1 (isInfEl_hOf θ V BV hB u hu) ?_ f hf hvac (io x w)
    simp only [e1]
    exact isInfEl_one hθ W (onb M) hT
  · have hB : ∀ τ, IsUnit (BV τ).det := fun τ => Matrix.isUnit_det_of_left_inverse (hBV τ)
    have hT : ∀ τ, IsUnit (onb M τ).det := fun τ => by
      unfold onb; exact Matrix.isUnit_nonsing_inv_det_iff.mpr (isUnit_fr M τ)
    have hF := hFE hLine ψ θ V W χV χW ω (fun _ => 1) (cart M) BV (onb M) p a e hψ hω.real hθ hω.datum ha hp hW hV
      (fun τ => by rw [← hαV τ]; exact hχV τ) (fun τ => by rw [← hαW τ]; exact hχW τ)
      (fun τ => ⟨by rw [Matrix.mul_one], by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one],
        by rw [Matrix.mul_one]; exact hV τ⟩)
      (fun τ => cart_isCartanInv M τ) (fun τ => ⟨hBV τ, Matrix.one_mul _⟩) (fun τ => onb_props M p τ (hM τ).1)
    intro τ k hk v u hu w
    rw [h2 τ k hk v u hu w]
    have hkp := kAt_props p τ (M.ε τ) (hM τ).1 k hk
    refine hF (blk1 p (kAt τ k)) (blk2 p (kAt τ k)) (fun _ => 1)
      (first_diagonal_block_unitary p hp (kAt τ k) (fun τ' => (hkp τ').1) (fun τ' => (hkp τ').2))
      (second_diagonal_block_unitary p hp (kAt τ k) (fun τ' => (hkp τ').1) (fun τ' => (hkp τ').2))
      (fun _ => one_mem _) 1 (atTau θ W τ ((M.fr τ)⁻¹ * k * M.fr τ)) (isInfEl_one hθ V BV hB) ?_ f hf hvac _
    refine isInfEl_atTau hθ W τ _ (frk_unitary M τ k hk) _ ?_ ?_
    · rw [block_diagonal_of_blocks_eq p (kAt τ k) (fun τ' => (hkp τ').1) τ, kAt_self]
      unfold onb
      rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_fr M τ)]
    · intro τ' hne
      rw [block_diagonal_of_blocks_eq p (kAt τ k) (fun τ' => (hkp τ').1) τ', kAt_ne k hne, Matrix.mul_one, Matrix.mul_nonsing_inv _ (hT τ')]
end Formalism.IndefR.Fock.IoExist
