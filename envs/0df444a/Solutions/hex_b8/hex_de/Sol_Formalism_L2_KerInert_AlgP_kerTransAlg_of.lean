-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.kerTransAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:00.224415+00:00
-- url     : https://prove2.me/submissions/4d042581-b9d1-42b6-bc86-d8fedb310367

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_f0.hex_d7.Thm_Formalism_L2_KerInert_AlgP_translation_operator_analytic
import Theorems.hex_ab.hex_1b.Thm_Formalism_L2_KerInert_AlgP_coefInMv_prodFn
import Theorems.hex_87.hex_17.Thm_Formalism_L2_KerInert_AlgP_prodFn_analytic
import Theorems.hex_ae.hex_ce.Thm_Formalism_L2_KerInert_AlgP_coefInMv_sum
import Theorems.hex_16.hex_00.Thm_Formalism_L2_KerInert_AlgP_coefInMv_comp_lin
import Theorems.hex_94.hex_08.Thm_Formalism_L2_KerInert_AlgP_exists_nf
import Theorems.hex_4f.hex_11.Thm_Formalism_L2_KerInert_AlgP_rootOfUnity_mem_Qbar
import Theorems.hex_d0.hex_6c.Thm_Formalism_L2_KerInert_AlgP_sqrtNat_mem_Qbar
import Theorems.hex_54.hex_c0.Thm_Formalism_L2_KerInert_AlgP_gC_mat_mem
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_29.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_betaSemi
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_44.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_selfDual
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_ae.hex_f3.Thm_Formalism_L2_KerInert_AlgP_finite_iSup
import Theorems.hex_1d.hex_45.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_theta_eq_kernel
import Theorems.hex_24.hex_3b.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_translate
import Theorems.hex_ed.hex_72.Thm_Formalism_L2_KerInert_AlgP_kapAlg_all
import Theorems.hex_81.hex_20.Thm_Formalism_L2_KerInert_AlgP_opU_smul
import Theorems.hex_80.hex_6c.Thm_Formalism_L2_Ker_Base_kappa_ne_zero
import Theorems.hex_1f.hex_a2.Thm_Formalism_L2_Ker_KapChoice_kappa_ne_zero
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_fc.hex_d9.Thm_Formalism_L2_Th1_H_taylorMvLinear
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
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
import Theorems.hex_c5.hex_a8.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a
import Theorems.hex_be.hex_5f.Thm_P2M_Formalism_L2_Th1_H_quadraticSemicharacter_identity_reformulated__7c2ebc9ec6cd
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
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.H (imgLat pow4 stdLat relIdx altE IsReps dualLat)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (B : Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (h1 : PeriodPairTranscendence B.L B.ω₀) : KerTransAlg B := by
  intro t ht
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.stdOK B hcc hδ
  have sd := hS
  obtain ⟨S, hSr⟩ := (Formalism.L2.Th1.H.repsExist _ _ _ sd.idx₁).1
  have hshape := Formalism.L2.Th1.H.quadraticSemicharacter_identity_reformulated₂ B.L B.ω₀ D.what₂.Tau (Ker.hOne B.L D.what₂.Tau) B.lamM _ _ B.gC hS
    B.kappa B.thMM (fourth_tensor_theta_eq_kernel B hS) S hSr t
  set v : Fin 4 × D.what₂.Tau → ℂ := B.gC (fun w => t w.2) with hv_def
  set th := Formalism.L2.Th1.F.th0 B.L (B.ω₀ / 2) with hth
  set r : (Fin 4 × D.what₂.Tau → ℂ) → ℂ := fun x => B.kappa * ((Real.sqrt (relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
      (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM))) : ℝ) : ℂ)⁻¹
      * alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau)) x
      * Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (stdH B.L (Fin 4 × D.what₂.Tau)) v x : ℂ)) with hr
  set f : (Fin 4 × D.what₂.Tau → ℂ) → Fin 4 × D.what₂.Tau → ℂ → ℂ :=
    fun x w => Formalism.L2.Th1.F.opU B.L (v w + x w) th with hf
  set G : (Fin 4 × D.what₂.Tau → ℂ) → ℂ := fun y => ∑ x ∈ S, r x * Formalism.L2.Th1.H.prodFn (f x) y with hG
  have hthd : Differentiable ℂ th := (Formalism.L2.Th1.F.th0Basic B.L B.ω₀ sd.per sd.half).1

  have hT : Formalism.L2.Th1.H.opU (stdH B.L (Fin 4 × D.what₂.Tau)) (diag4 t) (kerB B) = fun z => B.kappa⁻¹ * G (B.gC z) := by
    have h4 : tens4 (Formalism.L2.Th1.H.opU (matH (Ker.hOne B.L D.what₂.Tau)) t B.thMM)
        = B.kappa • Formalism.L2.Th1.H.opU (stdH B.L (Fin 4 × D.what₂.Tau)) (diag4 t) (kerB B) := by
      rw [fourth_tensor_translate, fourth_tensor_theta_eq_kernel B hS, opU_smul]
      rfl
    funext z
    have hz := hshape (B.gC z)
    rw [LinearEquiv.symm_apply_apply, h4] at hz
    rw [show G (B.gC z) = B.kappa * Formalism.L2.Th1.H.opU (stdH B.L (Fin 4 × D.what₂.Tau)) (diag4 t) (kerB B) z from hz.symm,
      ← mul_assoc, inv_mul_cancel₀ B.kappa_ne_zero, one_mul]

  obtain ⟨m, hm, hmt⟩ := ht
  have hmv : (m : ℂ) • v ∈ imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM) := by
    refine AddSubgroup.mem_map.2 ⟨(m : ℂ) • (fun w : Fin 4 × D.what₂.Tau => t w.2), fun a => hmt, ?_⟩
    show B.gC ((m : ℂ) • fun w : Fin 4 × D.what₂.Tau => t w.2) = (m : ℂ) • v
    rw [map_smul]
  obtain ⟨N1, hN1, hup⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.up B
  have htor : ∀ x ∈ S, ∀ w, ∃ N : ℕ, 0 < N ∧ (N : ℂ) * (v w + x w) ∈ B.L.lattice := by
    intro x hx w
    have ha := ((AddSubgroup.mem_pi Set.univ).1 (hup _ hmv)) w (Set.mem_univ _)
    have hb := ((AddSubgroup.mem_pi Set.univ).1 (hup _ (hSr.1 x hx))) w (Set.mem_univ _)
    refine ⟨N1 * m, Nat.mul_pos hN1 hm, ?_⟩
    have e : ((N1 * m : ℕ) : ℂ) * (v w + x w) = (N1 • ((m : ℂ) • v)) w + m • ((N1 • x) w) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact add_mem ha (nsmul_mem hb m)

  have hrQ : ∀ x ∈ S, r x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro x hx
    have hx2 := hSr.1 x hx
    refine mul_mem (mul_mem (mul_mem (mem_algebraicClosure_iff.2 (kapAlg_all B)) (inv_mem (sqrtNat_mem_Qbar _))) ?_) ?_
    · rcases sd.betaSemi.1 x hx2 with h | h
      · rw [h]; exact one_mem _
      · rw [h]; exact neg_mem (one_mem _)
    · have hdual : (m : ℂ) • v ∈ dualLat (stdH B.L (Fin 4 × D.what₂.Tau))
          (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) := by
        rw [sd.selfDual]
        exact hmv
      obtain ⟨k, hk⟩ := hdual x hx2
      have hk' : (m : ℂ) * (altE (stdH B.L (Fin 4 × D.what₂.Tau)) v x : ℂ) = (k : ℂ) := by
        have e : altE (stdH B.L (Fin 4 × D.what₂.Tau)) ((m : ℂ) • v) x
            = (m : ℝ) * altE (stdH B.L (Fin 4 × D.what₂.Tau)) v x := by
          simp only [altE, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_im, Complex.natCast_re,
            Complex.natCast_im, zero_mul, add_zero]
        rw [e] at hk
        exact_mod_cast hk
      refine rootOfUnity_mem_Qbar (k := 2 * m) (Nat.mul_pos two_pos hm) ?_
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨-k, ?_⟩
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * hk'

  let T0 : Finset ℂ := insert B.kappa⁻¹ (S.image r ∪ (Finset.univ ×ˢ Finset.univ).image
    (fun p : (Fin 4 × D.what₂.Tau) × (Fin 4 × D.what₂.Tau) =>
      LinearMap.toMatrix' (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) p.1 p.2))
  have hT0 : ∀ y ∈ T0, y ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; exact inv_mem (mem_algebraicClosure_iff.2 (kapAlg_all B))
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact hrQ x hx
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      exact gC_mat_mem B p.1 p.2
  obtain ⟨M0, hM0f, hM0⟩ := exists_nf T0 hT0
  let Mh : (Fin 4 × D.what₂.Tau → ℂ) → (Fin 4 × D.what₂.Tau) → IntermediateField ℚ ℂ := fun x w =>
    if h : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * (v w + x w) ∈ B.L.lattice then (h1 _ h).choose else ⊥
  have hMhf : ∀ x w, FiniteDimensional ℚ (Mh x w) := by
    intro x w
    by_cases h : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * (v w + x w) ∈ B.L.lattice
    · have e : Mh x w = (h1 _ h).choose := dif_pos h
      rw [e]
      exact (h1 _ h).choose_spec.1
    · have e : Mh x w = ⊥ := dif_neg h
      rw [e]
      infer_instance
  let M : IntermediateField ℚ ℂ := M0 ⊔ ⨆ x : {x // x ∈ S}, ⨆ w : Fin 4 × D.what₂.Tau, Mh x.1 w
  have hMf : FiniteDimensional ℚ M := by
    have : FiniteDimensional ℚ (⨆ x : {x // x ∈ S}, ⨆ w : Fin 4 × D.what₂.Tau, Mh x.1 w : IntermediateField ℚ ℂ) :=
      finite_iSup _ fun x => finite_iSup _ fun w => hMhf x.1 w
    exact IntermediateField.finiteDimensional_sup M0 _
  have hM0le : M0 ≤ M := le_sup_left
  have hMhle : ∀ x ∈ S, ∀ w, Mh x w ≤ M := fun x hx w =>
    le_trans (le_trans (le_iSup (fun w => Mh x w) w)
      (le_iSup (fun y : {x // x ∈ S} => ⨆ w : Fin 4 × D.what₂.Tau, Mh y.1 w) ⟨x, hx⟩)) le_sup_right
  have hcoef : ∀ x ∈ S, ∀ w, CoefIn1 (f x w) M := by
    intro x hx w k
    have h := htor x hx w
    have e : Mh x w = (h1 _ h).choose := dif_pos h
    have hk := (h1 _ h).choose_spec.2 k
    rw [← e] at hk
    exact hMhle x hx w hk
  have hfan : ∀ x w, AnalyticOnNhd ℂ (f x w) Set.univ := fun x w => translation_operator_analytic B.L _ hthd
  have hfd : ∀ x w, Differentiable ℂ (f x w) := by
    intro x w z
    exact ((hfan x w) z (Set.mem_univ _)).differentiableAt
  have hGc := coefInMv_sum S r (fun x => Formalism.L2.Th1.H.prodFn (f x)) (fun x => prodFn_analytic (f x) (hfd x)) M
    (fun x hx => hM0le (hM0 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem r hx)))))
    (fun x hx => coefInMv_prodFn M (f x) (fun w => hfan x w 0 (Set.mem_univ _)) (hcoef x hx))
  have hmat : ∀ i j, LinearMap.toMatrix' (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) i j ∈ M :=
    fun i j => hM0le (hM0 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩))))
  have hGcomp := coefInMv_comp_lin G (hGc.2 0 (Set.mem_univ _))
    (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) M hmat hGc.1
  have hGan : AnalyticAt ℂ (fun z => G (B.gC z)) 0 := by
    have hl := (LinearMap.toContinuousLinearMap
      (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))).analyticAt 0
    exact AnalyticAt.comp (g := G) (hGc.2 _ (Set.mem_univ _)) hl
  refine ⟨M, hMf, ?_⟩
  rw [hT]
  intro ν
  rw [(Formalism.L2.Th1.H.taylorMvLinear _ (fun z => G (B.gC z)) (fun z => G (B.gC z)) hGan hGan).2 B.kappa⁻¹,
    MvPowerSeries.coeff_C_mul]
  exact mul_mem (hM0le (hM0 _ (Finset.mem_insert_self _ _))) (hGcomp ν)
end Formalism.L2.KerInert.AlgP
