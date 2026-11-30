-- Prove2me | solution 1 for GlobalTheory.RatRow.pull_eq_smul_iop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:36.986922+00:00
-- url     : https://prove2.me/submissions/64d80707-956f-424f-b7aa-3d43f83284e9

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_be.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDvdMulInvolutionAddOne
import Definitions.hex_3c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddingsStatement
import Definitions.hex_8b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLatticesStatement
import Definitions.hex_ce.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhaseStatement
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_92.hex_ee.Thm_GlobalTheory_RatRow_moves_one
import Theorems.hex_be.hex_eb.Thm_GlobalTheory_RatRow_klat
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_RatRow_isRat_one
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_RatRow_hf_unitary
import Theorems.hex_20.hex_17.Thm_GlobalTheory_RatRow_mulV_comm
import Theorems.hex_a3.hex_57.Thm_GlobalTheory_RatRow_mulV_scalar
import Theorems.hex_33.hex_f4.Thm_GlobalTheory_RatRow_revM_mul_self
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_RatRow_adj_revM
import Theorems.hex_e1.hex_43.Thm_GlobalTheory_RatRow_halfM_mul_self
import Theorems.hex_18.hex_77.Thm_GlobalTheory_RatRow_adj_halfM
import Theorems.hex_99.hex_1e.Thm_GlobalTheory_RatRow_revM_mul_halfM
import Theorems.hex_73.hex_4f.Thm_GlobalTheory_RatRow_integral_diagonal
import Theorems.hex_28.hex_d7.Thm_GlobalTheory_RatRow_integral_one
import Theorems.hex_1d.hex_dd.Thm_GlobalTheory_RatRow_det_mul_conj
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_f8.hex_fb.Thm_GlobalTheory_NegOneNorm_exists_norm_eq_neg_one
import Theorems.hex_75.hex_66.Thm_GlobalTheory_NormSum_mem_ratG_intG
import Theorems.hex_77.hex_67.Thm_GlobalTheory_RatEqui_Hf_mulV
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_RatEqui_adj_one
import Theorems.hex_f5.hex_8c.Thm_GlobalTheory_RatEqui_embT_conj
import Theorems.hex_29.hex_59.Thm_GlobalTheory_RatEqui_mulV_mulV
import Theorems.hex_5a.hex_fa.Thm_GlobalTheory_RatEqui_mulV_one
import Theorems.hex_7b.hex_5b.Thm_GlobalTheory_RatEqui_mulV_sub_left
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_RatEqui_mulV_sub_right
import Theorems.hex_f7.hex_cd.Thm_GlobalTheory_RatEqui_pull_eq
import Theorems.hex_26.hex_32.Thm_GlobalTheory_T_det_rationalMatrixTwoSidedMul_eq_prod_embeddings
import Theorems.hex_cb.hex_fe.Thm_GlobalTheory_T_rationalMatrixMul_thetaLattices
import Theorems.hex_eb.hex_0a.Thm_GlobalTheory_T_unitaryThetaConstant_eq_inverseDeterminantPhase
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_ThetaStab_moves_one
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatRow
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.RatRow
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ), Even N → Even N' → ∀ th ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'), ∀ (γA : GA D N) (γ : Matrix (Fin N) (Fin N) D.host.E) (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), IsRat D (γA : GL (Fin N) (AE D)) γ → (1 - γ).det ≠ 0 → Moves D (γA : GL (Fin N) (AE D)) L₁ → pull D (tor0 D cc δ) γ 1 th = (∏ τ, embT D τ γ.det ^ (-((N' / 2 : ℕ) : ℤ))) • Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L₁ (stdL D N')) th := by
  intro D cc δ hc N N' hN hN' th hth γA γ L₁ hr hdet hm
  have hu : γ * adj D γ = 1 := (mem_ratG_intG D N).2.2.2.1 γA γ hr
  have hu' : adj D γ * γ = 1 := mul_eq_one_comm.1 hu
  obtain ⟨hint, hden, hmov⟩ := GlobalTheory.T.rationalMatrixMul_thetaLattices D cc δ hc N N'
  let u : VC D N N' ≃ₗ[ℂ] VC D N N' := LinearEquiv.ofLinear (mulV D 1 (adj D γ)) (mulV D 1 γ)
    (LinearMap.ext fun z => by simp [mulV_mulV, hu, mulV_one])
    (LinearMap.ext fun z => by simp [mulV_mulV, hu', mulV_one])
  have ua : ∀ z, u z = mulV D 1 (adj D γ) z := fun _ => rfl
  have us : ∀ z, u.symm z = mulV D 1 γ z := fun _ => rfl
  have hid : LinearMap.id - (u.symm : VC D N N' →ₗ[ℂ] VC D N N') = mulV D 1 (1 - γ) :=
    LinearMap.ext fun z => by rw [mulV_sub_right, mulV_one]; rfl
  have hd : LinearMap.det (LinearMap.id - (u.symm : VC D N N' →ₗ[ℂ] VC D N N')) =
      ∏ τ, embT D τ (1 - γ).det ^ N' := by
    rw [hid, GlobalTheory.T.det_rationalMatrixTwoSidedMul_eq_prod_embeddings]; simp
  have hw : ∀ τ, embT D τ (1 - γ).det ≠ 0 := fun τ => (map_ne_zero _).2 hdet
  have key := GlobalTheory.T.unitaryThetaConstant_eq_inverseDeterminantPhase D cc δ hc N N' (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L₁ (stdL D N'))
    (klat _ (moves_one D N) (moves_one D N')) (klat _ hm (moves_one D N')) u
    (hf_unitary _ (by rw [adj_one, Matrix.one_mul]) (by rw [adj_adj, hu']))
    (hmov γA 1 γ 1 L₁ _ hr (isRat_one D N') hm (moves_one D N'))
    (by rw [hd]; exact Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (hw τ)) ?_
    (mulV D (halfM D N') 1) (mulV D (revM D N') 1) ?_
    (fun x => by rw [mulV_mulV, halfM_mul_self, Matrix.one_mul])
    (fun x y => by rw [Hf_mulV, adj_halfM, adj_one])
    (fun x => by rw [mulV_mulV, revM_mul_self, Matrix.one_mul, mulV_one])
    (hf_unitary _ (by rw [adj_revM, revM_mul_self]) (by rw [adj_one, Matrix.one_mul]))
    (fun x => by rw [mulV_mulV, mulV_mulV, revM_mul_halfM hN', Matrix.one_mul, mulV_sub_left])
    (fun x => mulV_comm _ _ x) (fun x => mulV_comm _ _ x) ?_ th hth
  · rw [pull_eq, adj_one]
    refine key.trans ?_
    congr 1
    obtain ⟨k, rfl⟩ := hN'
    rw [hd, norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib, show (k + k) / 2 = k by omega]
    refine Finset.prod_congr rfl fun τ _ => phase (hw τ) ?_ k
    rw [← embT_conj, ← map_mul, det_mul_conj hN hu]
  · obtain ⟨m₁, h₁, g₁⟩ := hden 1 (1 - γ)⁻¹
    obtain ⟨m₂, h₂, g₂⟩ := hden 1 ((1 - γ)⁻¹ * γ)
    have e : ∀ x : VC D N N', u.symm ((m₁ * m₂) • mulV D 1 (1 - γ)⁻¹ x) = (m₁ * m₂) • mulV D 1 ((1 - γ)⁻¹ * γ) x := by
      intro x
      rw [map_nsmul, us, mulV_mulV, Matrix.one_mul]
    refine ⟨m₁ * m₂, Nat.mul_pos h₁ h₂, fun x hx => ⟨(m₁ * m₂) • mulV D 1 (1 - γ)⁻¹ x, ?_, ?_, ?_⟩⟩
    · rw [mul_comm, mul_smul]; exact nsmul_mem (g₁ x hx) _
    · rw [e, mul_smul]; exact nsmul_mem (g₂ x hx) _
    · have h1 : (1 - γ)⁻¹ - (1 - γ)⁻¹ * γ = 1 := by
        have := Matrix.nonsing_inv_mul (1 - γ) (Ne.isUnit hdet)
        rwa [Matrix.mul_sub, Matrix.mul_one] at this
      rw [e, ← smul_sub, ← mulV_sub_right, h1, mulV_one]
  · refine fun x hx => ⟨hint _ _ (integral_diagonal fun i => ?_) integral_one x hx,
      hint _ _ (fun i j => ?_) integral_one x hx⟩
    · split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · rw [revM, Matrix.of_apply]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
  · intro M hM
    obtain ⟨l, b, hlb⟩ := GlobalTheory.NegOneNorm.exists_norm_eq_neg_one D M hM
    have hM' : (M : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hb : D.host.conj (b : D.host.E) = b := by
      have := congrArg D.host.conj hlb
      rw [map_mul, conj_conj, mul_comm, hlb, map_add, map_neg, map_one, map_mul, map_natCast] at this
      exact (mul_left_cancel₀ hM' (add_left_cancel this)).symm
    refine ⟨mulV D (Matrix.diagonal fun _ => (l : D.host.E)) 1, mulV D (Matrix.diagonal fun _ => (b : D.host.E)) 1,
      fun x hx => ⟨hint _ _ (integral_diagonal fun _ => l.2) integral_one x hx,
        hint _ _ (integral_diagonal fun _ => b.2) integral_one x hx⟩,
      fun x => mulV_comm _ _ x, fun x => mulV_comm _ _ x, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
    · rw [mulV_mulV, mulV_mulV, halfM, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    · rw [Hf_mulV, adj_one, adj, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose]
      simp only [hb]
    · have h : ∀ τ, embT D τ l * (starRingEnd ℂ) (embT D τ l) = -1 + M * embT D τ b := by
        intro τ
        rw [← embT_conj, ← map_mul, hlb]; simp
      simp only [Hf, mulV_scalar, ← neg_div, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      linear_combination (x τ i j * (starRingEnd ℂ) (y τ i j)) * h τ
end GlobalTheory.RatRow
