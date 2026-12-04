-- Prove2me | solution 1 for GlobalTheory.DSId.LowCharGap.compress_of_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:35:55.459484+00:00
-- url     : https://prove2.me/submissions/8a8de7c9-5a06-43d6-a523-cdc6e2824c9d

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_ef.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormulaStatement
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeriesStatement
import Definitions.hex_b5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivarianceStatement
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedKStatement
import Definitions.hex_84.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantsScalarOnLowestKTypeCoefficientsStatement
import Definitions.hex_b5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeCompressionFormulaOfStrictLowestKTypeStatement
import Definitions.hex_4c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneLargeGapsStatement
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeInfinitesimalCharLargeGap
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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_6c.hex_d4.Thm_Formalism_REAL_polar
import Theorems.hex_88.hex_90.Thm_GlobalTheory_Dec_FormF_K_UJ
import Theorems.hex_68.hex_00.Thm_GlobalTheory_Dec_FormF_K_inv
import Theorems.hex_33.hex_81.Thm_GlobalTheory_Dec_FormF_K_star
import Theorems.hex_47.hex_e8.Thm_GlobalTheory_Dec_FormF_P_star
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Dec_FormF_Phi_star
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_Dec_FormF_URep_K
import Theorems.hex_4b.hex_b7.Thm_GlobalTheory_Dec_FormF_exp_posDef
import Theorems.hex_ee.hex_3f.Thm_GlobalTheory_Dec_FormF_exp_star
import Theorems.hex_ad.hex_3a.Thm_GlobalTheory_Dec_FormF_inner_rep_K
import Theorems.hex_fc.hex_e9.Thm_GlobalTheory_Dec_FormF_map_star_ct
import Theorems.hex_90.hex_22.Thm_GlobalTheory_Dec_FormF_map_star_mul
import Theorems.hex_51.hex_c6.Thm_GlobalTheory_Dec_FormF_map_star_star
import Theorems.hex_43.hex_b4.Thm_GlobalTheory_Dec_FormF_muConj
import Theorems.hex_07.hex_a6.Thm_GlobalTheory_Dec_FormF_psEntry
import Theorems.hex_42.hex_35.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainstLinear_apply
import Theorems.hex_47.hex_11.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainst_apply
import Theorems.hex_53.hex_02.Thm_GlobalTheory_T_phi_positive_definite_cholesky_formula
import Theorems.hex_93.hex_65.Thm_GlobalTheory_T_psi_polar_decomposition_equivariance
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
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainstLinear_apply
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainst_apply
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.DSId.LowCharGap
open GlobalTheory.Dec.FormF
variable {n : ℕ}
private theorem star_mem_Kset_of_mem {ε : Fin n → Bool} {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) :
    star k ∈ Kset ε := by
  have hk' : k ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ k * Jm ε = Jm ε * k := hk
  have h := congrArg star hk'.2
  simp only [star_mul] at h
  have hJ : star (Jm ε) = Jm ε := by rw [Matrix.star_eq_conjTranspose, Jm_conjTranspose]
  rw [hJ] at h
  show star k ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ star k * Jm ε = Jm ε * star k
  exact ⟨Unitary.star_mem hk'.1, h.symm⟩
private theorem posDef_conjTranspose_mul_exp_mul {ε : Fin n → Bool} {m X : Matrix (Fin n) (Fin n) ℂ} (hm : m ∈ Kset ε)
    (hX : inP ε X) : (mᴴ * NormedSpace.exp X * m).PosDef := by
  have hm' : m ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ m * Jm ε = Jm ε * m := hm
  have hu : mᴴ * m = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hm'.1
  apply Matrix.PosDef.conjTranspose_mul_mul_same (exp_posDef hX)
  intro a b hab
  have := congrArg (fun x => (mᴴ).mulVec x) hab
  simpa only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] using this
end GlobalTheory.DSId.LowCharGap
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DSId GlobalTheory.DSId.LowCharGap
open GlobalTheory.Dec.FormF
variable {n : ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.DSId.LowCharGap
theorem _root_.solution (hF : FormulaGap) {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hlam : IsHCParam lam) (hσ : IsDS ε lam σ)
    {h : ℝ} (hgap : GapAtLeast ε lam h) (hh : 120 * (n : ℝ) * ((rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (hS : IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ)) {w : lowKSub ε lam σ}
    (hw : IsHighestUnit ε lam σ (w : H))
    {τ : Matrix (Fin n) (Fin n) ℂ → (lowKSub ε lam σ →L[ℂ] lowKSub ε lam σ)} (hτ : IsTau ε (lowK ε lam) τ w)
    (hτσ : ∀ k ∈ Kset ε, ∀ v : lowKSub ε lam σ, (τ k v : H) = σ (k.map star) v) :
    ∀ g ∈ UJset ε, ∀ u v : lowKSub ε lam σ,
      ⟪(v : H), σ g u⟫_ℂ = ⟪v, Psi ε lam τ w (g.map star) u⟫_ℂ := by
  intro g hg u v
  obtain ⟨-, -, hU, -, -, -, -⟩ := id hσ
  have hKU : IsURepOn (Kset ε) σ := URep_K hU
  obtain ⟨⟨-, hmul⟩, -, hcont⟩ := id hU
  obtain ⟨hfin, hstab, -, -, -⟩ := id hS
  obtain ⟨k, X, hk, hX, rfl⟩ := (polar n ε).1 g hg
  have hsk : star k ∈ Kset ε := star_mem_Kset_of_mem hk
  have hkb : k.map star ∈ Kset ε := K_star hk
  have hXb : inP ε (X.map star) := P_star hX
  have hXg : inG ε X := hX.1
  have hexp : NormedSpace.exp X ∈ UJset ε := by
    have h1 := expUJ n ε X hXg 1
    simp only [Complex.ofReal_one, one_smul] at h1
    exact h1
  have hv'mem : σ (star k) (v : H) ∈ lowKSub ε lam σ := hstab _ hsk _ v.2
  have hcontτ : ∀ y : lowKSub ε lam σ, ContinuousOn (fun m => τ m y) (Kset ε) := by
    intro y
    have h1 : ContinuousOn (fun m : Matrix (Fin n) (Fin n) ℂ => σ (m.map star) (y : H)) (Kset ε) :=
      (hcont (y : H)).comp (continuous_id.matrix_map continuous_star).continuousOn
        (fun m hm => K_UJ (K_star hm))
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact h1.congr (fun m hm => hτσ m hm y)
  have hF' := hF n ε lam H σ hlam hσ h hgap hh (w : H) hw X hX (u : H) u.2 (σ (star k) (v : H)) hv'mem
  have hP := psEntry GlobalTheory.T.phi_positive_definite_cholesky_formula n ε lam (lowKSub ε lam σ) τ w hfin hcontτ
    (NormedSpace.exp (X.map star)) (exp_posDef hXb) u ⟨σ (star k) (v : H), hv'mem⟩
  have hC := muConj n ε (fun m => Phi lam (m⁻¹ * NormedSpace.exp (X.map star) * m) *
    (⟪(⟨σ (star k) (v : H), hv'mem⟩ : lowKSub ε lam σ), τ m w⟫_ℂ * ⟪τ m w, u⟫_ℂ))
  try simp only [] at hC
  have hconj : (k * NormedSpace.exp X).map star = k.map star * NormedSpace.exp (X.map star) := by
    rw [map_star_mul, exp_star]
  rw [hconj, (GlobalTheory.T.psi_polar_decomposition_equivariance n ε lam (lowKSub ε lam σ) τ w hlam hτ).1 _ hkb _ hXb,
    ContinuousLinearMap.comp_apply, hmul k (K_UJ hk) _ hexp, ContinuousLinearMap.comp_apply]
  have e1 : ⟪(v : H), σ k (σ (NormedSpace.exp X) (u : H))⟫_ℂ =
      ⟪σ (star k) (v : H), σ (NormedSpace.exp X) (u : H)⟫_ℂ := by
    rw [inner_rep_K hKU hsk, star_star]
  have e2 : ⟪v, τ (k.map star) (ps ε lam τ w (NormedSpace.exp (X.map star)) u)⟫_ℂ =
      ⟪(⟨σ (star k) (v : H), hv'mem⟩ : lowKSub ε lam σ), ps ε lam τ w (NormedSpace.exp (X.map star)) u⟫_ℂ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, hτσ _ hkb, map_star_star]
    have h5 := inner_rep_K hKU hsk (v : H) ((ps ε lam τ w (NormedSpace.exp (X.map star)) u : lowKSub ε lam σ) : H)
    rw [star_star] at h5
    exact h5.symm
  rw [e1, e2, hF', hP, ← hC]
  congr 1
  congr 1
  funext k'
  have hm : toMK k' ∈ Kset ε := by rw [← range_toMK ε]; exact Set.mem_range_self k'
  have hmb := K_star hm
  rw [Submodule.coe_inner, Submodule.coe_inner, hτσ _ hmb, map_star_star]
  rw [K_inv hmb, K_inv hm, map_star_ct, ← exp_star, ← map_star_mul, ← map_star_mul, Phi_star]
  have hpos := (GlobalTheory.T.phi_positive_definite_cholesky_formula n lam _ (posDef_conjTranspose_mul_exp_mul hm hX)).2.1
  have him : (Phi lam ((toMK k')ᴴ * NormedSpace.exp X * toMK k')).im = 0 := by
    have h2 := (Complex.lt_def.mp hpos).2
    rw [Complex.zero_im] at h2
    linarith
  have hreal : star (Phi lam ((toMK k')ᴴ * NormedSpace.exp X * toMK k')) =
      Phi lam ((toMK k')ᴴ * NormedSpace.exp X * toMK k') :=
    Complex.ext (by simp [Complex.star_def]) (by simp [Complex.star_def, him])
  rw [hreal]
  try rfl
end GlobalTheory.DSId.LowCharGap
