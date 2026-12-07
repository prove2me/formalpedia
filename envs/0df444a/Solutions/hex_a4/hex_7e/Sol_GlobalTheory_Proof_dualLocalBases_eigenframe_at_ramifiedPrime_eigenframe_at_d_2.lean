-- Prove2me | solution 2 for GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime.eigenframe_at_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:28.321555+00:00
-- url     : https://prove2.me/submissions/9f2d8dbf-9041-4244-ba1b-2c40d59f337d

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColR
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairsStatement
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralEigenCombination
import Definitions.hex_f9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormLeOneHostBaseModuleAtDStatement
import Definitions.hex_1f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalBasisUnitScalarsExistStatement
import Definitions.hex_a8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFrameHermitianFormTraceRealPlacesStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFrameColumnsScaledStandardVectorsStatement
import Definitions.hex_19.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualLocalBasesPairDualModRootMinusDStatement
import Definitions.hex_6b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairEmbeddingsCongrModRootMinusDStatement
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualFramePairedBlocksDiagonalModRootStatement
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualLocalBasesEigenframeAtRamifiedPrime
import Theorems.hex_e8.hex_38.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_tauEmb_eq_iota
import Theorems.hex_c7.hex_59.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_outer_mem_YYl
import Theorems.hex_31.hex_49.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_smul_vecF_mem_laF
import Theorems.hex_d1.hex_f0.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_matH_act_adjoint
import Theorems.hex_b6.hex_1b.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_act_mem_laF
import Theorems.hex_8f.hex_b7.Thm_P2M_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_conj_conj__4e0aa0965b11
import Theorems.hex_b1.hex_a5.Thm_GlobalTheory_Proof_dualLocalBases_eigenframe_at_ramifiedPrime_sum_le_one
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_40.hex_a8.Thm_GlobalTheory_Proof_IntegralEigenCombination_eigGen_integral_comb
import Theorems.hex_c9.hex_60.Thm_GlobalTheory_T_dualFrame_columns_scaled_standard_vectors
import Theorems.hex_56.hex_24.Thm_GlobalTheory_T_dualFrame_hermitian_form_trace_real_places
import Theorems.hex_fc.hex_49.Thm_GlobalTheory_T_dualFrame_paired_blocks_diagonal_mod_root
import Theorems.hex_19.hex_03.Thm_GlobalTheory_T_dual_local_bases_pair_dual_mod_root_minus_d
import Theorems.hex_4c.hex_85.Thm_GlobalTheory_T_inertiaInvolution_realPlacePairs
import Theorems.hex_48.hex_7f.Thm_GlobalTheory_T_local_basis_unit_scalars_exist
import Theorems.hex_db.hex_16.Thm_GlobalTheory_T_padic_norm_le_one_host_base_module_at_d
import Theorems.hex_fa.hex_8a.Thm_GlobalTheory_T_pair_embeddings_congr_mod_root_minus_d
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.MainNotions.G (HH)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime
open GlobalTheory.DFrame
namespace GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (X : Fields) (s : Seam D X), s.Ok → ∀ (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0), CmOK a₀ b₀ c₀ D.host.d → (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TaylorLogMetric.admitted D N N' L L' → ∀ (p : ℕ) [Fact p.Prime] (lm : TaylorLogMetric.Qbar →+* ℂ_[p]), p = D.host.d → ∀ ι : ℂ ≃+* ℂ_[p], Formalism.L2.KerInert.IotaExt lm ι → ∀ (cD : D.what₂.Tau → ℂ), IsDgen D cD → ∀ (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E) (κ : D.what₂.Tau → ℂ_[p]), GlobalTheory.KerStd.StdBases D lm L P → GlobalTheory.KerStd.StdBases D lm L' P' → (∀ τ, ‖κ τ‖ ≤ ‖TaylorLogMetric.lamC lm (cD τ)‖) → ∃ u : HH D → ℂ_[p], (∀ t, ‖u t‖ ≤ 1) ∧ ∀ L₁ L₁', TaylorLogMetric.admitted D N N' L₁ L₁' → TaylorLogMetric.EqAt D p L L₁ → TaylorLogMetric.EqAt D p L' L₁' → ∃ (J : Type) (_ : Fintype J) (v : J → DVar X.Tau N N' → ℂ) (A : J → (Bool × HH D) × Fin N × Fin N' → ℂ_[p]) (cE sE : D.host.E ≃+* D.host.E) (δE : D.host.E) (emb : Bool × HH D → (D.host.E →+* ℂ_[p])) (act : 𝓞 D.host.E → (DVar X.Tau N N' → ℂ) →ₗ[ℂ] (DVar X.Tau N N' → ℂ)), Formalism.L2.Th1.GD.IsEigenFrame ι (cmL a₀ b₀ D.host.d ha hd lam hlam) (ι (Complex.I * ((Real.sqrt D.host.d : ℝ) : ℂ))) (Formalism.L2.AlgTh.hSc X.Tau N N' (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹) (s.laF (TaylorLogMetric.tor0 D cc δ) L₁ L₁') D.host.E cE sE δE emb act v A u ∧ ∀ i x, frameM (ι : ℂ →+* ℂ_[p]) v A i x = κ (s.iT i.1) * TaylorLogMetric.chgB D lm P P' (s.iT i.1, i.2) ((0 : ZMod 1), (tauPl D x.1, x.2)) := by
  intro D cc δ hcc hδ X s hs a₀ b₀ c₀ ha hd lam hlam hcm hlat N N' L L' hadm p _ lm hp ι hι cD hcD P P' κ hP hP' hκ
  obtain ⟨cE, sE, δE, hcE, hδ2, hcδ, hsδ, hss, hsc, hinj, hδc, hpair, hkur, hbij, hsg⟩ := GlobalTheory.T.inertiaInvolution_realPlacePairs D p hp ι
  have htau : ∀ (τ : D.what₂.Tau) (y : D.host.E), TaylorLogMetric.tauEmb D lm τ y = ι (TaylorLogMetric.embT D τ y) := tauEmb_eq_iota D p lm ι hι
  have htauR : ∀ z : Bool × HH D, TaylorLogMetric.tauEmb D lm (tauPl D z) = ⇑(rho D ι z) := fun z => funext fun y => htau _ y
  have heig := fun z : Bool × HH D => GlobalTheory.Proof.IntegralEigenCombination.eigGen_integral_comb D cD hcD p lm (tauPl D z)
  choose n r a hr ha hsum using heig
  set c0 : Bool × HH D → ℂ_[p] := fun z => TaylorLogMetric.lamC lm (cD (tauPl D z)) with hc0
  set cκ : Bool × HH D → ℂ_[p] := fun z => κ (tauPl D z) / c0 z with hcκdef
  have hcκ1 : ∀ z, ‖cκ z‖ ≤ 1 := by
    intro z
    simp only [hcκdef, norm_div]
    by_cases h0 : ‖c0 z‖ = 0
    · rw [h0, div_zero]; exact zero_le_one
    · exact div_le_one_of_le₀ (hκ _) (norm_nonneg _)
  have hcκ : ∀ z, cκ z * c0 z = κ (tauPl D z) := by
    intro z
    by_cases h0 : c0 z = 0
    · have h1 := hκ (tauPl D z)
      rw [show TaylorLogMetric.lamC lm (cD (tauPl D z)) = 0 from h0, norm_zero] at h1
      rw [h0, mul_zero]; exact (norm_le_zero_iff.1 h1).symm
    · simp only [hcκdef]; field_simp
  have hA0 : ∀ z (α α' : Σ z : Bool × HH D, Fin (n z)), ‖rho D ι z (a α.1 α.2 * D.host.conj (a α'.1 α'.2))‖ ≤ 1 := by
    intro z α α'
    rw [map_mul, norm_mul]
    refine mul_le_one₀ (GlobalTheory.T.padic_norm_le_one_host_base_module_at_d D p hp _ _ (ha _ _)) (norm_nonneg _) ?_
    exact GlobalTheory.T.padic_norm_le_one_host_base_module_at_d D p hp ((rho D ι z).comp (D.host.conj : D.host.E →+* D.host.E)) _ (ha _ _)
  have hgc : ∀ z α, ‖gc D cκ r z α‖ ≤ 1 := by
    intro z α
    unfold gc
    split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (hcκ1 z) (norm_nonneg _) (hr _ _)
    · simp
  have hu : ∀ t, ‖uu D ι cκ r a t‖ ≤ 1 := by
    intro t
    unfold uu
    refine sum_le_one _ _ fun α => sum_le_one _ _ fun α' => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hgc _ _) (norm_nonneg _) (hA0 _ _ _)) (norm_nonneg _) (hgc _ _)
  refine ⟨uu D ι cκ r a, hu, fun L₁ L₁' hadm₁ hL hL' => ?_⟩
  · have hPW : ∀ z, TaylorLogMetric.LocBasisW D (rho D ι z) L (P (tauPl D z)) := fun z => by
      have := hP.1 (tauPl D z); rwa [htauR] at this
    have hP'W : ∀ z, TaylorLogMetric.LocBasisW D (rho D ι z) L' (P' (tauPl D z)) := fun z => by
      have := hP'.1 (tauPl D z); rwa [htauR] at this
    have hden := fun z : Bool × HH D => GlobalTheory.T.local_basis_unit_scalars_exist D p (rho D ι z) N N' L L₁ L' L₁' (P (tauPl D z)) (P' (tauPl D z))
      hadm₁.2.2.1.1 hL hL' (hPW z) (hP'W z)
    choose σ σ' hσ hσ' hrow hcol using hden
    obtain ⟨⟨hth1, hth0⟩, hcong⟩ := GlobalTheory.T.pair_embeddings_congr_mod_root_minus_d D p hp ι cE sE δE hcE hδ2 hsδ hss hpair hkur
    have hdualP : ∀ t, ((P (tauPl D (true, t))).map D.host.conj).transpose * P (tauPl D (false, t)) = 1 := fun t => by
      have := hP.2.2 hp (tauPl D (false, t)); rwa [(hsg t).1] at this
    have hdualP' : ∀ t, ((P' (tauPl D (true, t))).map D.host.conj).transpose * P' (tauPl D (false, t)) = 1 := fun t => by
      have := hP'.2.2 hp (tauPl D (false, t)); rwa [(hsg t).1] at this
    have hσ0 : ∀ z, rho D ι z (σ z : D.host.E) ≠ 0 := fun z => norm_ne_zero_iff.1 (by rw [hσ z]; exact one_ne_zero)
    have hσ0' : ∀ z, rho D ι z (σ' z : D.host.E) ≠ 0 := fun z => norm_ne_zero_iff.1 (by rw [hσ' z]; exact one_ne_zero)
    have hframe := GlobalTheory.T.dualFrame_columns_scaled_standard_vectors D p lm ι htau X s n N N' a r cκ c0 P P' σ σ' hσ0 hσ0' (fun z => (hPW z).1) hsum
    have hfr : ∀ (i : DVar X.Tau N N') (x : (Bool × HH D) × Fin N × Fin N'),
        frameM (ι : ℂ →+* ℂ_[p]) (fun j => vecF D s (mat D a P P' σ σ' j)) (coef D ι cκ r σ σ') i x =
          κ (s.iT i.1) * TaylorLogMetric.chgB D lm P P' (s.iT i.1, i.2) ((0 : ZMod 1), (tauPl D x.1, x.2)) := by
      intro i x
      rw [hframe]
      by_cases h : tauPl D x.1 = s.iT i.1
      · rw [hcκ, h]
      · simp [TaylorLogMetric.chgB, h]
    have hmem : ∀ j : JJ D n N N', mat D a P P' σ σ' j ∈ TaylorLogMetric.YYl D L₁ L₁' := by
      intro j
      refine outer_mem_YYl D N N' L₁ L₁' (a j.1.1 j.1.2) (colR D P' σ' j.2.2) (rowL D P σ j.2.1) (ha _ _) (hcol _ _) ?_
      intro x hx
      obtain ⟨o, ho⟩ := hrow j.2.1.1 j.2.1.2 x hx
      refine ⟨o, ?_⟩
      rw [ho, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowL]; ring
    have hsep : ∀ τ ρ : Bool × HH D, ρ ≠ τ → ∀ α' : (Σ z : Bool × HH D, Fin (n z)),
        ∑ α, gc D cκ r τ α * rho D ι ρ (a α.1 α.2 * D.host.conj (a α'.1 α'.2)) = 0 := by
      intro τ ρ hne α'
      rw [Fintype.sum_sigma]
      have h1 : ∀ z (k : Fin (n z)), gc D cκ r τ ⟨z, k⟩ * rho D ι ρ (a z k * D.host.conj (a α'.1 α'.2)) =
          if z = τ then cκ τ * rho D ι ρ (D.host.conj (a α'.1 α'.2)) * (r z k * rho D ι ρ (a z k)) else 0 := by
        intro z k
        unfold gc
        split_ifs with hz
        · subst hz; rw [map_mul]; ring
        · rw [zero_mul]
      simp only [h1]
      rw [Finset.sum_eq_single τ]
      · simp only [if_true, ← Finset.mul_sum]
        have := hsum τ (tauPl D ρ)
        rw [htauR] at this
        rw [this, if_neg (fun h => hne (hbij.1 h)), mul_zero]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ τ) h
    have hd1 := (GlobalTheory.T.dual_local_bases_pair_dual_mod_root_minus_d D p ι _ hth0 hcong P σ hσ hdualP).1
    have hd2 := (GlobalTheory.T.dual_local_bases_pair_dual_mod_root_minus_d D p ι _ hth0 hcong P' σ' hσ' hdualP').2
    refine ⟨JJ D n N N', inferInstance, fun j => vecF D s (mat D a P P' σ σ' j), coef D ι cκ r σ σ', cE, sE, δE,
      rho D ι, act D s N N', ⟨hδ2, hcδ, hsδ, fun y => by rw [hcE (cE y), hcE y, conj_conj'], hss, hsc, ?_,
      fun τ ρ => by simp only [rho, RingHom.coe_comp, Function.comp_apply, hδc (tauPl D τ) (tauPl D ρ)],
      fun t y => by simp only [rho, RingHom.coe_comp, Function.comp_apply, hpair], fun τ y hy => hkur _ y hy,
      fun e e' he x y => matH_act_adjoint D X s N N' _ e e' (by rw [he, hcE]) x y,
      fun e x hx => act_mem_laF D cc δ X s N N' L₁ L₁' e x hx,
      fun j ω hω => smul_vecF_mem_laF D cc δ X s N N' L₁ L₁' _ (hmem j) ω (by rw [← hlat]; exact hω), ?_, ?_,
      GlobalTheory.T.dualFrame_paired_blocks_diagonal_mod_root D p ι X s _ _ n N N' a cκ r P P' σ σ' _ hth1 (fun A B => GlobalTheory.T.dualFrame_hermitian_form_trace_real_places D X s _ _ hlat hbij N N' A B p ι) hsep
        hu hd1 hd2⟩, hfr⟩
    · intro z z' h
      apply hinj
      refine RingHom.ext fun y => ι.injective ?_
      have := congrArg (fun f : D.host.E →+* ℂ_[p] => f y) h
      simpa [rho] using this
    · intro j x
      unfold coef GlobalTheory.DFrame.pc
      rw [norm_mul, norm_mul]
      refine mul_le_one₀ (mul_le_one₀ (hgc _ _) (norm_nonneg _) ?_) (norm_nonneg _) ?_
      · split_ifs
        · rw [norm_inv, hσ]; simp
        · simp
      · split_ifs
        · rw [norm_inv, hσ']; simp
        · simp
    · intro e x i
      have hact : ∀ i' : DVar X.Tau N N', (act D s N N' e) (Pi.single i' 1) i =
          if i = i' then TaylorLogMetric.embT D (s.iT i.1) (e : D.host.E) else 0 := by
        intro i'
        simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp only [hfr, Formalism.L2.Th1.GD.mapVec, hact]
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg (Ne.symm hb), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
      by_cases h : tauPl D x.1 = s.iT i.1
      · rw [← h]; rfl
      · simp [TaylorLogMetric.chgB, h]
end GlobalTheory.Proof.dualLocalBases_eigenframe_at_ramifiedPrime
