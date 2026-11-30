-- Prove2me | solution 1 for GlobalTheory.GaussMean.RealDensity.density_at_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:20.081186+00:00
-- url     : https://prove2.me/submissions/8d7a4488-fa0e-42be-9722-92a0a0ca576e

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianRapidDecay
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_25.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonalStatement
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreservingStatement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensityStatement
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Theorems.hex_da.hex_56.Thm_GlobalTheory_GaussMean_RealDensity_selfDual_map
import Theorems.hex_8e.hex_d9.Thm_GlobalTheory_GaussMean_RealDensity_selfDual_complex
import Theorems.hex_87.hex_d7.Thm_GlobalTheory_GaussMean_RealDensity_exists_coord_base
import Theorems.hex_c3.hex_fa.Thm_GlobalTheory_GaussMean_RealDensity_exists_coord_space
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_GaussMean_RealDensity_trace_form
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_T_gaussian_pushforward_density
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_T_self_dual_measure_real_diagonal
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.GaussMean.RealDensity
private theorem exists_coord_homeomorph_tensor (I : AutInst) (θ : InfinitePlace I.F → (Ainf I.F ⊗[I.F] I.E →+* ℂ))
    (hθ : ∀ v, Formalism.MainNotions.StandardLattice.IsInfEmb (I.φ v) (θ v)) :
    ∃ Ψ : (Ainf I.F ⊗[I.F] I.E) ≃ₜ+ (InfinitePlace I.F → ℂ), ∀ z v, Ψ z v = θ v z := by
  obtain ⟨a, ha⟩ := exists_coord_base I θ hθ
  have hcm := (GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND I.F I.E I.cm).1
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 2) I.F I.E) := ⟨Module.finBasisOfFinrankEq I.F I.E I.cm.deg2⟩
  let B : Module.Basis (Fin 2) (Ainf I.F) (Ainf I.F ⊗[I.F] I.E) := Algebra.TensorProduct.basis (Ainf I.F) b
  have hBk : ∀ k, B k = (1 : Ainf I.F) ⊗ₜ[I.F] b k := fun k => Algebra.TensorProduct.basis_apply b k
  have : IsModuleTopology (Ainf I.F) (Ainf I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have : ContinuousAdd (Ainf I.F ⊗[I.F] I.E) := IsModuleTopology.toContinuousAdd (Ainf I.F) (Ainf I.F ⊗[I.F] I.E)
  have hcE : Continuous B.equivFun := IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
  have hcEs : Continuous B.equivFun.symm :=
    IsModuleTopology.continuous_of_linearMap B.equivFun.symm.toLinearMap

  have hsum : ∀ z v, θ v z = ∑ k, ((a (B.equivFun z k) v : ℝ) : ℂ) * I.φ v (b k) := by
    intro z v
    conv_lhs => rw [← B.sum_equivFun z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBk, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← ha, ← (hθ v).1 (b k), ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

  have hD : ∀ v, (I.φ v (b 0) * (starRingEnd ℂ) (I.φ v (b 1))).im ≠ 0 := by
    intro v hzero
    have h0 : b 0 ≠ 0 := b.ne_zero 0
    have hφ0 : I.φ v (b 0) ≠ 0 := (map_ne_zero (I.φ v)).2 h0
    have hφ0' : (starRingEnd ℂ) (I.φ v (b 0)) ≠ 0 := (map_ne_zero _).2 hφ0
    have hreal : (starRingEnd ℂ) (I.φ v (b 1 / b 0)) = I.φ v (b 1 / b 0) := by
      rw [map_div₀, map_div₀, div_eq_div_iff hφ0' hφ0]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hzero ⊢ <;>
        linarith
    have hfix : I.cm.sig (b 1 / b 0) = b 1 / b 0 :=
      (I.φ v).injective (by rw [hcm.2.2.2, ← starRingEnd_apply, hreal])
    obtain ⟨f, hf⟩ := (I.cm.fixed (b 1 / b 0)).1 hfix
    have hx : b 1 = f • b 0 := by
      rw [Algebra.smul_def, hf, div_mul_cancel₀ _ h0]
    have := congrArg (fun z => b.repr z 1) hx
    simp [Module.Basis.repr_self] at this
  have hD' : ∀ v, (I.φ v (b 1) * (starRingEnd ℂ) (I.φ v (b 0))).im ≠ 0 := by
    intro v h
    apply hD v
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith

  let t : Fin 2 → InfinitePlace I.F → ℂ → ℝ := fun k v w =>
    (w * (starRingEnd ℂ) (I.φ v (b (k + 1)))).im /
      (I.φ v (b k) * (starRingEnd ℂ) (I.φ v (b (k + 1)))).im
  have ht0 : ∀ v w, t 0 v w = (w * (starRingEnd ℂ) (I.φ v (b 1))).im /
      (I.φ v (b 0) * (starRingEnd ℂ) (I.φ v (b 1))).im := fun v w => rfl
  have ht1 : ∀ v w, t 1 v w = (w * (starRingEnd ℂ) (I.φ v (b 0))).im /
      (I.φ v (b 1) * (starRingEnd ℂ) (I.φ v (b 0))).im := fun v w => rfl
  have hnz : ∀ v, -((I.φ v (b 0)).re * (I.φ v (b 1)).im) + (I.φ v (b 0)).im * (I.φ v (b 1)).re ≠ 0 ∧
      -((I.φ v (b 1)).re * (I.φ v (b 0)).im) + (I.φ v (b 1)).im * (I.φ v (b 0)).re ≠ 0 := by
    intro v
    have h0 := hD v
    have h1 := hD' v
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 h1
    constructor
    · intro h; apply h0; linarith
    · intro h; apply h1; linarith
  have ht : ∀ v (r : Fin 2 → ℝ) k,
      t k v (∑ j, ((r j : ℝ) : ℂ) * I.φ v (b j)) = r k := by
    intro v r k
    obtain ⟨h0, h1⟩ := hnz v
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [ht0, div_eq_iff (hD v), Fin.sum_univ_two]
      simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    · rw [ht1, div_eq_iff (hD' v), Fin.sum_univ_two]
      simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
  have ht' : ∀ v (w : ℂ), ∑ j, ((t j v w : ℝ) : ℂ) * I.φ v (b j) = w := by
    intro v w
    have e0 : t 0 v w * (I.φ v (b 0) * (starRingEnd ℂ) (I.φ v (b 1))).im =
        (w * (starRingEnd ℂ) (I.φ v (b 1))).im := by rw [ht0, div_mul_cancel₀ _ (hD v)]
    have e1 : t 1 v w * (I.φ v (b 1) * (starRingEnd ℂ) (I.φ v (b 0))).im =
        (w * (starRingEnd ℂ) (I.φ v (b 0))).im := by rw [ht1, div_mul_cancel₀ _ (hD' v)]
    have hD0 := hD v
    rw [Fin.sum_univ_two]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at e0 e1 hD0
    apply Complex.ext <;>
      simp only [Complex.add_im, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im] <;>
      apply mul_left_cancel₀ hD0
    · linear_combination (I.φ v (b 0)).re * e0 - (I.φ v (b 1)).re * e1
    · linear_combination (I.φ v (b 0)).im * e0 - (I.φ v (b 1)).im * e1
  refine ⟨{ toFun := fun z v => θ v z
            invFun := fun w => B.equivFun.symm (fun k => a.symm (fun v => t k v (w v)))
            left_inv := ?_
            right_inv := ?_
            map_add' := fun z z' => funext fun v => map_add (θ v) z z'
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun z v => rfl⟩
  · intro z
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    rw [a.symm_apply_eq]
    funext v
    change t k v (θ v z) = a (B.equivFun z k) v
    rw [hsum z v]
    exact ht v (fun j => a (B.equivFun z j) v) k
  · intro w
    funext v
    change θ v (B.equivFun.symm (fun k => a.symm (fun v' => t k v' (w v')))) = w v
    rw [hsum, LinearEquiv.apply_symm_apply]
    simp only [a.apply_symm_apply]
    exact ht' v (w v)
  · refine continuous_pi fun v => ?_
    have : (fun z => θ v z) = fun z => ∑ k, ((a (B.equivFun z k) v : ℝ) : ℂ) * I.φ v (b k) :=
      funext fun z => hsum z v
    show Continuous (fun z => θ v z)
    rw [this]
    exact continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp ((continuous_apply v).comp
      (a.continuous.comp ((continuous_apply k).comp hcE)))).mul continuous_const
  · exact hcEs.comp (continuous_pi fun k => a.symm.continuous.comp (continuous_pi fun v =>
      ((Complex.continuous_im.comp ((continuous_apply v).mul continuous_const)).div_const _)))
end GlobalTheory.GaussMean.RealDensity
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensity
namespace GlobalTheory.GaussMean.RealDensity
theorem _root_.solution : ∀ (I : AutInst) (θ : InfinitePlace I.F → (Ainf I.F ⊗[I.F] I.E →+* ℂ)), 2 ≤ I.n → (∀ v, Formalism.MainNotions.StandardLattice.IsInfEmb (I.φ v) (θ v)) → ∀ (lamv : InfinitePlace I.F → ℝ) (χ : Ainf I.F → ℂ), (∀ v, lamv v ≠ 0) → (∀ x, χ x = Complex.exp (2 * Real.pi * Complex.I * ((∑ v, lamv v * (θ v (x ⊗ₜ[I.F] (1 : I.E))).re : ℝ) : ℂ))) → ∀ (μi : Measure (Fin 1 → Fin I.n → Ainf I.F ⊗[I.F] I.E)) (νi : Measure (Ainf I.F)), SelfDual μi (fun X Y => χ (BR (Ainf I.F) I.cm.sig I.J X Y)) → SelfDual νi (fun s t => χ (s * t)) → ∀ Fi : Ainf I.F → ℂ, IsContDensity μi (fun X => qR (Ainf I.F) I.cm.sig I.J (X 0)) id νi (fun X => ((∏ v, gauss ((I.P v)⁻¹ *ᵥ fun i => θ v (X 0 i)) : ℝ) : ℂ)) Fi → ∀ s : Bool, Fi (sgn (Ainf I.F) s) = ((∏ v, 2 ^ I.n * |lamv v| ^ ((I.n : ℝ) - 1 / 2) * gaussDens (I.ε v) (sgn ℝ s) : ℝ) : ℂ) := by
  intro I θ hn hθ lamv χ hlam hχ μi νi hμ hν Fi hF s
  obtain ⟨a, ha⟩ := exists_coord_base I θ hθ
  obtain ⟨T, hT⟩ := exists_coord_space I θ hθ
  obtain ⟨Ψ, -⟩ := exists_coord_homeomorph_tensor I θ hθ

  have : IsModuleTopology (Ainf I.F) (Ainf I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Ainf I.F ⊗[I.F] I.E) :=
    IsModuleTopology.topologicalAddGroup (Ainf I.F) (Ainf I.F ⊗[I.F] I.E)
  have : SecondCountableTopology (Ainf I.F ⊗[I.F] I.E) := Ψ.toHomeomorph.secondCountableTopology
  have : BorelSpace (Ainf I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have : BorelSpace (Ainf I.F) := ⟨rfl⟩

  let d : InfinitePlace I.F → Fin I.n → ℝ := fun v i => lamv v * (if I.ε v i then 2 else -2)
  have hd : ∀ v i, d v i ≠ 0 := fun v i => mul_ne_zero (hlam v) (by split_ifs <;> norm_num)
  have hpair : ∀ X Y, χ (BR (Ainf I.F) I.cm.sig I.J X Y) =
      (fun x y : InfinitePlace I.F → Fin I.n → ℂ => Complex.exp (2 * Real.pi * Complex.I *
        ((∑ v, ∑ i, d v i * ((x v i).re * (y v i).re + (x v i).im * (y v i).im) : ℝ) : ℂ)))
        (T X) (T Y) := by
    intro X Y
    have key : ∀ v, lamv v * (θ v (Algebra.trace (Ainf I.F) (Ainf I.F ⊗[I.F] I.E)
        (hR (Ainf I.F) I.cm.sig I.J (X 0) (Y 0)) ⊗ₜ[I.F] (1 : I.E))).re =
          ∑ i, d v i * ((T X v i).re * (T Y v i).re + (T X v i).im * (T Y v i).im) := by
      intro v
      rw [trace_form I v (θ v) (hθ v), Complex.ofReal_re, Finset.mul_sum, hT X v, hT Y v]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [d]
      ring
    have hBR : BR (Ainf I.F) I.cm.sig I.J X Y = Algebra.trace (Ainf I.F) (Ainf I.F ⊗[I.F] I.E)
        (hR (Ainf I.F) I.cm.sig I.J (X 0) (Y 0)) := by
      simp [BR]
    rw [hBR, hχ]
    simp only [key]
  have hμeq := selfDual_complex d hd (μi.map T) (selfDual_map T hμ hpair)

  have hmult : ∀ x y : Ainf I.F, ∀ v, a (x * y) v = a x v * a y v := by
    intro x y v
    apply Complex.ofReal_injective
    rw [← ha, Complex.ofReal_mul, ← ha, ← ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hνpair : ∀ x y : Ainf I.F, χ (x * y) =
      (fun s t : InfinitePlace I.F → ℝ => Complex.exp (2 * Real.pi * Complex.I *
        ((∑ v, lamv v * (s v * t v) : ℝ) : ℂ))) (a x) (a y) := by
    intro x y
    rw [hχ]
    simp only [ha, Complex.ofReal_re, hmult]
  have hνeq := GlobalTheory.T.self_dual_measure_real_diagonal (InfinitePlace I.F) lamv hlam (νi.map a) (selfDual_map a hν hνpair)

  have hq : ∀ X, a (qR (Ainf I.F) I.cm.sig I.J (X 0)) = fun v => qEps (I.ε v) (T X v) := by
    intro X
    funext v
    apply Complex.ofReal_injective
    rw [← ha]
    have hhalf : θ v (algebraMap I.F (Ainf I.F) (1 / 2) ⊗ₜ[I.F] (1 : I.E)) = 1 / 2 := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
        (hθ v).1, I.φ_over, map_div₀, map_one, map_ofNat]
    rw [qR, ← mul_one (1 : I.E), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hhalf,
      trace_form I v (θ v) (hθ v), hT X v]
    simp only [qEps, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    split_ifs <;> push_cast <;> ring

  have hTme : MeasurableEmbedding T := T.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hame : MeasurableEmbedding a := a.toHomeomorph.isClosedEmbedding.measurableEmbedding
  set c1 : ℝ := ∏ v, ∏ i, |d v i| with hc1
  set c2 : ℝ := ∏ v, √|lamv v| with hc2
  have hc1pos : 0 < c1 := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => abs_pos.2 (hd v i)
  have hc2pos : 0 < c2 := Finset.prod_pos fun v _ => Real.sqrt_pos.2 (abs_pos.2 (hlam v))

  let G : (InfinitePlace I.F → ℝ) → ℂ := fun t => ((c2 / c1 : ℝ) : ℂ) * Fi (a.symm t)
  have hGc : Continuous G := continuous_const.mul (hF.1.comp a.symm.continuous)
  have hGint : ∀ S : Set (InfinitePlace I.F → ℝ), IsCompact S →
      ∫ y in (fun (y : InfinitePlace I.F → Fin I.n → ℂ) (v : InfinitePlace I.F) => qEps (I.ε v) (y v)) ⁻¹' S,
        ((∏ v, gauss (y v) : ℝ) : ℂ) = ∫ b in S, G b := by
    intro S hS
    have hS' : IsCompact (a.symm '' S) := hS.image a.symm.continuous
    have h := hF.2 (a.symm '' S) hS'
    rw [Set.image_id] at h

    have hL : ∫ X in (fun X => qR (Ainf I.F) I.cm.sig I.J (X 0)) ⁻¹' (a.symm '' S),
        ((∏ v, gauss ((I.P v)⁻¹ *ᵥ fun i => θ v (X 0 i)) : ℝ) : ℂ) ∂μi =
        (c1 : ℂ) * ∫ y in (fun (y : InfinitePlace I.F → Fin I.n → ℂ) (v : InfinitePlace I.F) =>
          qEps (I.ε v) (y v)) ⁻¹' S, ((∏ v, gauss (y v) : ℝ) : ℂ) := by
      have hpre : (fun X => qR (Ainf I.F) I.cm.sig I.J (X 0)) ⁻¹' (a.symm '' S) =
          T ⁻¹' ((fun (y : InfinitePlace I.F → Fin I.n → ℂ) (v : InfinitePlace I.F) =>
            qEps (I.ε v) (y v)) ⁻¹' S) := by
        ext X
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨t, ht, hts⟩
          rw [← hq X, ← hts, a.apply_symm_apply]
          exact ht
        · intro hX
          refine ⟨_, hX, ?_⟩
          rw [← hq X, a.symm_apply_apply]
      rw [hpre]
      have h1 := hTme.setIntegral_map (μ := μi)
        (fun y : InfinitePlace I.F → Fin I.n → ℂ => ((∏ v, gauss (y v) : ℝ) : ℂ))
        ((fun (y : InfinitePlace I.F → Fin I.n → ℂ) (v : InfinitePlace I.F) => qEps (I.ε v) (y v)) ⁻¹' S)
      simp only [hT] at h1
      rw [← h1, hμeq, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc1pos.le,
        Complex.real_smul]
    have hR' : ∫ b in a.symm '' S, Fi b ∂νi = (c2 : ℂ) * ∫ t in S, Fi (a.symm t) := by
      have hpre : a.symm '' S = a ⁻¹' S := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩
          rwa [a.apply_symm_apply]
        · intro hx
          exact ⟨a x, hx, a.symm_apply_apply x⟩
      rw [hpre]
      have h1 := hame.setIntegral_map (μ := νi) (fun t => Fi (a.symm t)) S
      simp only [a.symm_apply_apply] at h1
      rw [← h1, hνeq, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc2pos.le,
        Complex.real_smul]
    rw [hL, hR'] at h
    simp only [G]
    rw [integral_const_mul]
    have hc1' : (c1 : ℂ) ≠ 0 := by exact_mod_cast hc1pos.ne'
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hc1']
    linear_combination h
  have hfin := GlobalTheory.T.gaussian_pushforward_density (InfinitePlace I.F) I.n I.ε G hGc hGint (a (sgn (Ainf I.F) s))

  have hsg : a (sgn (Ainf I.F) s) = fun _ => sgn ℝ s := by
    funext v
    apply Complex.ofReal_injective
    rw [← ha]
    cases s
    · show θ v ((-1 : Ainf I.F) ⊗ₜ[I.F] (1 : I.E)) = ((-1 : ℝ) : ℂ)
      rw [TensorProduct.neg_tmul, map_neg, ← Algebra.TensorProduct.one_def, map_one]
      simp
    · show θ v ((1 : Ainf I.F) ⊗ₜ[I.F] (1 : I.E)) = ((1 : ℝ) : ℂ)
      rw [← Algebra.TensorProduct.one_def, map_one]
      simp
  rw [hsg] at hfin
  have hfin' := hfin (fun v => by cases s <;> simp [sgn])
  simp only [G] at hfin'
  rw [show Fi (sgn (Ainf I.F) s) = Fi (a.symm (fun _ => sgn ℝ s)) by rw [← hsg, a.symm_apply_apply]]
  have hcc : (c2 / c1 : ℝ) ≠ 0 := div_ne_zero hc2pos.ne' hc1pos.ne'
  rw [← mul_right_inj' (Complex.ofReal_ne_zero.2 hcc), hfin']

  have hconst : ∀ v, 2 ^ I.n * |lamv v| ^ ((I.n : ℝ) - 1 / 2) = (∏ i, |d v i|) / √|lamv v| := by
    intro v
    have hl : 0 < |lamv v| := abs_pos.2 (hlam v)
    have hdi : ∀ i, |d v i| = 2 * |lamv v| := fun i => by
      simp only [d]; split_ifs <;> simp [abs_mul] <;> ring
    simp only [hdi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.rpow_sub hl, Real.rpow_natCast, Real.sqrt_eq_rpow, mul_pow]
    field_simp
  simp only [hconst, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [hc1, hc2]
  push_cast
  field_simp
  have hA : (∏ v, ((√|lamv v| : ℝ) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    exact_mod_cast (Real.sqrt_pos.2 (abs_pos.2 (hlam v))).ne'
  have hB : (∏ v, ∏ i, ((|d v i| : ℝ) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (abs_pos.2 (hd v i)).ne'
  rw [mul_assoc, mul_div_assoc, div_self (mul_ne_zero hA hB), mul_one]
end GlobalTheory.GaussMean.RealDensity
