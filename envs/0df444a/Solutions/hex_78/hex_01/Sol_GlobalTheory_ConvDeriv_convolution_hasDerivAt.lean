-- Prove2me | solution 1 for GlobalTheory.ConvDeriv.convolution_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:37:04.938118+00:00
-- url     : https://prove2.me/submissions/1d6e68f2-1be7-4d75-b36e-e1cb2fbefe29

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
import Theorems.hex_38.hex_5b.Thm_GlobalTheory_ConvDeriv_hasDerivAt_integral
import Theorems.hex_b7.hex_65.Thm_GlobalTheory_ConvDeriv_expU_zero
import Theorems.hex_c9.hex_fa.Thm_GlobalTheory_ConvDeriv_expU_add
import Theorems.hex_7f.hex_60.Thm_GlobalTheory_ConvDeriv_expU_inv
import Theorems.hex_ad.hex_d9.Thm_GlobalTheory_ConvDeriv_hasDerivAt_exp_mul
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ConvDeriv_continuous_expU
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_0c.hex_bd.Thm_GlobalTheory_LocalL2Isometry_ext_integrableOn
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_RightRegFund_Good_mul
import Theorems.hex_29.hex_48.Thm_GlobalTheory_T_adelicUnitaryHaar_bi_invariant
import Theorems.hex_98.hex_20.Thm_GlobalTheory_T_finiteAdelicUnitary_congruenceTopology
import Theorems.hex_48.hex_95.Thm_GlobalTheory_T_rightRegularRep_unitary_stronglyContinuous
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.ConvDeriv
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end General
private lemma uMat_expU_inv_mul {n : ℕ} {ε : Fin n → Bool} (X : gLie ε) (t : ℝ) (g : UJ ε) :
    uMat ((expU (t • X))⁻¹ * g) =
      NormedSpace.exp (t • ((-X : gLie ε) : Matrix (Fin n) (Fin n) ℂ)) * uMat g := by
  rw [expU_inv, ← Submodule.coe_smul, ← uMat_expU]
  rfl
end GlobalTheory.ConvDeriv
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
namespace GlobalTheory.ConvDeriv
theorem _root_.solution : ∀ (B : RowsAut) (A : (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) → ℂ) (χ : B.I.Gf → ℂ) (ψ : B.I.GA → ℂ) (E : gInf B), ContDiff ℝ ∞ A → HasCompactSupport A → Continuous χ → HasCompactSupport χ → (∀ y, ψ y = A (fun v i j => uMat (y.1 v) i j) * χ y.2) → Continuous ψ ∧ HasCompactSupport ψ ∧ ∃ ψ' : B.I.GA → ℂ, Continuous ψ' ∧ HasCompactSupport ψ' ∧ ∀ F : B.I.L2 B.μf B.fund, HasDerivAt (fun t : ℝ => B.R ((fun v => expU (t • E v)), 1) (∫ y, ψ y • B.R y F ∂(B.I.muA B.μf))) (∫ y, ψ' y • B.R y F ∂(B.I.muA B.μf)) 0 ∧ ∀ x : B.I.GA, HasDerivAt (fun t : ℝ => ∫ z, ψ ((x * ((fun v => expU (t • E v)), 1))⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf)) (∫ z, ψ' (x⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf)) 0 := by
  intro B A χ ψ E hA hAs hχ hχs hψ
  obtain ⟨hT2f, -, hSCf, -⟩ := GlobalTheory.T.finiteAdelicUnitary_congruenceTopology B.I
  haveI := hT2f
  haveI := hSCf
  haveI : IsFiniteMeasureOnCompacts (B.I.muA B.μf) := by
    unfold AutInst.muA
    infer_instance
  obtain ⟨-, hRmul, -, hRc, hRext⟩ := GlobalTheory.T.rightRegularRep_unitary_stronglyContinuous B
  haveI : (B.I.muA B.μf).IsMulLeftInvariant := ⟨fun g => (GlobalTheory.T.adelicUnitaryHaar_bi_invariant B.I B.μf).1 g⟩
  have hu : ∀ v, Continuous fun y : B.I.GA => uMat (y.1 v) := fun v =>
    (Units.continuous_val.comp continuous_subtype_val).comp ((continuous_apply v).comp continuous_fst)
  let m : B.I.GA → (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) := fun y v i j => uMat (y.1 v) i j
  let D : B.I.GA → (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) := fun y v i j =>
    ((((-(E v)) : gLie (B.I.ε v)) : Matrix (Fin B.I.n) (Fin B.I.n) ℂ) * uMat (y.1 v)) i j
  let ψ' : B.I.GA → ℂ := fun y => fderiv ℝ A (m y) (D y) * χ y.2
  let c : ℝ → B.I.GA := fun t => ((fun v => expU (t • E v)), 1)
  have hm : Continuous m :=
    continuous_pi fun v => continuous_pi fun i => continuous_pi fun j => (hu v).matrix_elem i j
  have hD : Continuous D :=
    continuous_pi fun v => continuous_pi fun i => continuous_pi fun j =>
      (continuous_const.matrix_mul (hu v)).matrix_elem i j
  obtain ⟨K1, hK1c, hK1⟩ : ∃ K1 : Set B.I.Ginf, IsCompact K1 ∧
      ∀ g : B.I.Ginf, (fun v i j => uMat (g v) i j :
        InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) ∈ tsupport A → g ∈ K1 := by
    refine ⟨Set.pi Set.univ fun v => (fun g : Formalism.REAL.UJ (B.I.ε v) => uMat g) ⁻¹'
        ((fun p => p v) '' tsupport A),
      isCompact_univ_pi fun v => (Formalism.REAL.isClosedEmbeddingMatrix B.I.n (B.I.ε v)).1.isCompact_preimage
        (hAs.isCompact.image (continuous_apply v)), ?_⟩
    intro g hg v _
    exact ⟨_, hg, rfl⟩
  have hsplit : ∀ y : B.I.GA, y ∉ K1 ×ˢ tsupport χ → m y ∉ tsupport A ∨ χ y.2 = 0 := by
    intro y hy
    rw [Set.mem_prod, not_and_or] at hy
    rcases hy with h | h
    · exact Or.inl fun h' => h (hK1 _ h')
    · exact Or.inr (image_eq_zero_of_notMem_tsupport h)
  have hψc : Continuous ψ := by
    rw [show ψ = fun y => A (m y) * χ y.2 from funext hψ]
    exact (hA.continuous.comp hm).mul (hχ.comp continuous_snd)
  have hψs : HasCompactSupport ψ := HasCompactSupport.intro (hK1c.prod hχs.isCompact) fun y hy => by
    rw [hψ]
    rcases hsplit y hy with h | h
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
    · rw [h, mul_zero]
  have hψ'c : Continuous ψ' :=
    (((hA.continuous_fderiv (by simp)).comp hm).clm_apply hD).mul (hχ.comp continuous_snd)
  have hψ's : HasCompactSupport ψ' := HasCompactSupport.intro (hK1c.prod hχs.isCompact) fun y hy => by
    show fderiv ℝ A (m y) (D y) * χ y.2 = 0
    rcases hsplit y hy with h | h
    · have h0 : fderiv ℝ A (m y) = 0 :=
        Function.notMem_support.1 fun h' => h (support_fderiv_subset ℝ h')
      rw [h0, ContinuousLinearMap.zero_apply, zero_mul]
    · rw [h, mul_zero]
  have hcc : Continuous c := (continuous_pi fun v => continuous_expU (E v)).prodMk continuous_const
  have hc0 : c 0 = 1 := by
    refine Prod.ext (funext fun v => ?_) rfl
    show expU ((0 : ℝ) • E v) = 1
    rw [_root_.zero_smul]
    exact expU_zero
  have hcadd : ∀ a b : ℝ, c (a + b) = c a * c b := fun a b =>
    Prod.ext (funext fun v => expU_add (E v) a b) (mul_one 1).symm
  have hd : ∀ y : B.I.GA, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0 := by
    intro y
    let P : ℝ → (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) := fun t v i j =>
      (NormedSpace.exp (t • (((-(E v)) : gLie (B.I.ε v)) : Matrix (Fin B.I.n) (Fin B.I.n) ℂ)) *
        uMat (y.1 v)) i j
    have hP : HasDerivAt P (D y) 0 := by
      rw [hasDerivAt_pi]
      intro v
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      intro j
      exact hasDerivAt_exp_mul _ _ i j
    have hP0 : P 0 = m y := by
      funext v i j
      simp only [P, m, _root_.zero_smul, NormedSpace.exp_zero, one_mul]
    have key : HasDerivAt (fun t => A (P t) * χ y.2) (ψ' y) 0 := by
      have h1 := ((hA.differentiable (by simp)) (P 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP
      rw [hP0] at h1
      exact h1.mul_const (χ y.2)
    have e : (fun t : ℝ => ψ ((c t)⁻¹ * y)) = fun t => A (P t) * χ y.2 := by
      funext t
      rw [hψ]
      refine congrArg₂ (· * ·) (congrArg A ?_) (congrArg χ ?_)
      · funext v i j
        exact congrFun (congrFun (uMat_expU_inv_mul (E v) t (y.1 v)) i) j
      · show (1 : B.I.Gf)⁻¹ * y.2 = y.2
        rw [_root_.inv_one, one_mul]
    rw [e]
    exact key
  refine ⟨hψc, hψs, ψ', hψ'c, hψ's, fun F => ⟨?_, fun x => ?_⟩⟩
  · have hint : Integrable (fun y => ψ y • B.R y F) (B.I.muA B.μf) :=
      (hψc.smul (hRc F)).integrable_of_hasCompactSupport hψs.smul_right
    have heq : (fun t => B.R (c t) (∫ y, ψ y • B.R y F ∂(B.I.muA B.μf))) =
        fun t => ∫ z, ψ ((1 * c t)⁻¹ * z) • B.R z F ∂(B.I.muA B.μf) := by
      funext t
      rw [← ContinuousLinearMap.integral_comp_comm _ hint]
      refine (integral_congr_ae ?_).trans
        (integral_mul_left_eq_self (fun z => ψ ((1 * c t)⁻¹ * z) • B.R z F) (c t))
      refine Filter.Eventually.of_forall fun y => ?_
      show B.R (c t) (ψ y • B.R y F) = ψ ((1 * c t)⁻¹ * (c t * y)) • B.R (c t * y) F
      rw [map_smul, one_mul, _root_.inv_mul_cancel_left, hRmul]
      rfl
    show HasDerivAt (fun t => B.R (c t) (∫ y, ψ y • B.R y F ∂(B.I.muA B.μf)))
      (∫ y, ψ' y • B.R y F ∂(B.I.muA B.μf)) 0
    rw [heq]
    have h := hasDerivAt_integral (B.I.muA B.μf) hcc hc0 hcadd hψc hψ'c hψs hd
      (f := fun z => B.R z F) (hRc F).aestronglyMeasurable
      (fun K hK => (hRc F).continuousOn.integrableOn_compact hK) 1
    simpa only [_root_.inv_one, one_mul] using h
  · have h := hasDerivAt_integral (B.I.muA B.μf) hcc hc0 hcadd hψc hψ'c hψs hd
      (f := B.I.ext F) (hRext F).2
      (fun K hK => by
        obtain ⟨M, hM⟩ := GlobalTheory.LocalL2Isometry.ext_integrableOn B K hK
        exact (hM F).1) x
    show HasDerivAt (fun t => ∫ z, ψ ((x * c t)⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf))
      (∫ z, ψ' (x⁻¹ * z) * B.I.ext F z ∂(B.I.muA B.μf)) 0
    simpa only [smul_eq_mul] using h
end GlobalTheory.ConvDeriv
