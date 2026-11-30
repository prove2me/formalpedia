-- Prove2me | solution 1 for GlobalTheory.GaussMean.RealDensityCc.density_at_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:02:33.862138+00:00
-- url     : https://prove2.me/submissions/be605d2e-5b1c-449c-9be8-45f98ce64504

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreserving
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_97.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSign
import Theorems.hex_17.hex_8d.Thm_GlobalTheory_GaussMean_RealDensityCc_selfDual_complex_eq
import Theorems.hex_98.hex_6d.Thm_GlobalTheory_GaussMean_RealDensityCc_density_eq_prod_of_isDens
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
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_87.hex_d7.Thm_GlobalTheory_GaussMean_RealDensity_exists_coord_base
import Theorems.hex_c3.hex_fa.Thm_GlobalTheory_GaussMean_RealDensity_exists_coord_space
import Theorems.hex_da.hex_56.Thm_GlobalTheory_GaussMean_RealDensity_selfDual_map
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_GaussMean_RealDensity_trace_form
import Theorems.hex_fc.hex_3c.Thm_GlobalTheory_SelfDualDiagReal_eq_of_selfDual_diag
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



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensityCc
open GlobalTheory.GaussMean.RealDensity GlobalTheory.GaussMean.Density Filter Topology
namespace GlobalTheory.GaussMean.RealDensityCc
theorem _root_.solution : ∀ (I : AutInst) (θ : InfinitePlace I.F → (Ainf I.F ⊗[I.F] I.E →+* ℂ)), (∀ v, Formalism.MainNotions.StandardLattice.IsInfEmb (I.φ v) (θ v)) → ∀ (lamv : InfinitePlace I.F → ℝ) (χ : Ainf I.F → ℂ), (∀ v, lamv v ≠ 0) → (∀ x, χ x = Complex.exp (2 * Real.pi * Complex.I * ((∑ v, lamv v * (θ v (x ⊗ₜ[I.F] (1 : I.E))).re : ℝ) : ℂ))) → ∀ (μi : Measure (Fin 1 → Fin I.n → Ainf I.F ⊗[I.F] I.E)) (νi : Measure (Ainf I.F)), SelfDual μi (fun X Y => χ (BR (Ainf I.F) I.cm.sig I.J X Y)) → SelfDual νi (fun s t => χ (s * t)) → ∀ (φ : InfinitePlace I.F → (Fin I.n → ℂ) → ℝ) (D : InfinitePlace I.F → ℝ → ℝ), (∀ v, Continuous (φ v) ∧ HasCompactSupport (φ v) ∧ IsDens (I.ε v) (φ v) (D v)) → ∀ Fi : Ainf I.F → ℂ, IsContDensityOn μi (fun X => qR (Ainf I.F) I.cm.sig I.J (X 0)) id νi {c | IsUnit c} (fun X => ((∏ v, φ v ((I.P v)⁻¹ *ᵥ fun i => θ v (X 0 i)) : ℝ) : ℂ)) Fi → ∀ s : Bool, Fi (sgn (Ainf I.F) s) = ((∏ v, 2 ^ I.n * |lamv v| ^ ((I.n : ℝ) - 1 / 2) * D v (sgn ℝ s) : ℝ) : ℂ) := by
  intro I θ hθ lam χ hlam hχ μ ν hμ hν φ D hφ Fi hF s
  obtain ⟨a, ha⟩ := exists_coord_base I θ hθ
  obtain ⟨T, hT⟩ := exists_coord_space I θ hθ
  have hform := fun v => trace_form I v (θ v) (hθ v)
  have h2 : Module.finrank I.F I.E = 2 := I.cm.deg2
  have : FiniteDimensional I.F I.E := Module.finite_of_finrank_pos (by rw [h2]; omega)
  have : IsModuleTopology (Ainf I.F) (Ainf I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have : IsTopologicalRing (Ainf I.F ⊗[I.F] I.E) := IsModuleTopology.isTopologicalRing (Ainf I.F) _
  have : SecondCountableTopology (Ainf I.F) := a.toHomeomorph.secondCountableTopology
  obtain ⟨e0⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := I.F) (E := I.E) (Ainf I.F)
  have : SecondCountableTopology (Ainf I.F ⊗[I.F] I.E) := e0.secondCountableTopology
  have : BorelSpace (Ainf I.F ⊗[I.F] I.E) := ⟨rfl⟩
  have : BorelSpace (Ainf I.F) := ⟨rfl⟩
  have hmul : ∀ x y v, a (x * y) v = a x v * a y v := fun x y v => by
    have : ((a (x * y) v : ℝ) : ℂ) = (a x v : ℝ) * (a y v : ℝ) := by
      rw [← ha, ← ha, ← ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact_mod_cast this
  have hone : ∀ v, a 1 v = 1 := fun v => by
    have : ((a 1 v : ℝ) : ℂ) = 1 := by
      rw [← ha]; exact map_one (θ v)
    exact_mod_cast this
  have hsgn : a (sgn (Ainf I.F) s) = fun _ => sgn ℝ s := by
    funext v
    cases s <;> simp [sgn, hone]
  have hhalf : ∀ v, a (algebraMap I.F (Ainf I.F) (1 / 2)) v = 1 / 2 := fun v => by
    have h1 : algebraMap I.F (Ainf I.F) (1 / 2) + algebraMap I.F (Ainf I.F) (1 / 2) = 1 := by
      rw [← map_add, add_halves, map_one]
    have := hone v
    rw [← h1, map_add, Pi.add_apply] at this
    linarith
  have htr : ∀ (X Y : Fin 1 → Fin I.n → Ainf I.F ⊗[I.F] I.E) v,
      a (Algebra.trace (Ainf I.F) (Ainf I.F ⊗[I.F] I.E) (hR (Ainf I.F) I.cm.sig I.J (X 0) (Y 0))) v =
        ∑ i, (if I.ε v i then 2 else -2) * ((T X v i).re * (T Y v i).re + (T X v i).im * (T Y v i).im) :=
    fun X Y v => by
      have := hform v (X 0) (Y 0)
      rw [ha] at this
      rw [hT, hT]
      exact_mod_cast this
  have hq : ∀ X, a (qR (Ainf I.F) I.cm.sig I.J (X 0)) = fun v => qEps (I.ε v) (T X v) := fun X => by
    funext v
    rw [qR, hmul, hhalf, htr, qEps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    split_ifs <;> ring
  have hν' := GlobalTheory.SelfDualDiagReal.eq_of_selfDual_diag _ lam hlam _ (selfDual_map a hν fun x y => by
    rw [hχ]; simp only [ha, Complex.ofReal_re, hmul])
  have hμ' := selfDual_complex_eq (fun v i => lam v * (if I.ε v i then 2 else -2))
    (fun v i => mul_ne_zero (hlam v) (by split_ifs <;> norm_num)) _ (selfDual_map T hμ fun x y => by
      rw [hχ]; simp only [ha, Complex.ofReal_re, BR, Fin.sum_univ_one, htr, Finset.mul_sum, mul_assoc])
  have hc : (∏ v, ∏ i, |lam v * (if I.ε v i then 2 else -2)|) = ∏ v, (2 * |lam v|) ^ I.n := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => 2 * |lam v|) fun i _ => by
      rw [abs_mul]; split_ifs <;> simp [mul_comm]]
    simp
  rw [hc] at hμ'
  set c : ℝ := ∏ v, (2 * |lam v|) ^ I.n with hcdef
  set c' : ℝ := ∏ v, √|lam v| with hc'def
  have hc0 : 0 < c := Finset.prod_pos fun v _ => pow_pos (mul_pos two_pos (abs_pos.2 (hlam v))) _
  have hc'0 : 0 < c' := Finset.prod_pos fun v _ => Real.sqrt_pos.2 (abs_pos.2 (hlam v))
  have heT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hea : MeasurableEmbedding a := a.toHomeomorph.measurableEmbedding
  have hunit : ∀ x : Ainf I.F, (∀ v, a x v ≠ 0) → IsUnit x := fun x hx => by
    refine IsUnit.of_mul_eq_one (a.symm fun v => (a x v)⁻¹) (a.injective ?_)
    funext v
    rw [hmul, ContinuousAddEquiv.apply_symm_apply, hone, mul_inv_cancel₀ (hx v)]
  have key := density_eq_prod_of_isDens _ I.n I.ε φ D (fun v => (hφ v).2.2)
    (fun b => ((c' / c : ℝ) : ℂ) * Fi (a.symm b))
    (continuousOn_const.mul (hF.1.comp a.symm.continuous.continuousOn fun b hb =>
      hunit _ (by simpa using hb))) (fun S hS hSU => by
      have h1 := hF.2 (a ⁻¹' S) (a.toHomeomorph.isCompact_preimage.2 hS) fun x hx => hunit x (hSU hx)
      have h3 := hea.setIntegral_map (μ := ν) (fun b => Fi (a.symm b)) S
      have h4 := heT.setIntegral_map (μ := μ) (fun y => ((∏ v, φ v (y v) : ℝ) : ℂ))
        ((fun y v => qEps (I.ε v) (y v)) ⁻¹' S)
      simp only [ContinuousAddEquiv.symm_apply_apply] at h3
      have h5 : (fun X => qR (Ainf I.F) I.cm.sig I.J (X 0)) ⁻¹' (id '' (a ⁻¹' S)) =
          T ⁻¹' ((fun y v => qEps (I.ε v) (y v)) ⁻¹' S) := by
        ext X
        simp only [Set.image_id, Set.mem_preimage, hq]
      rw [h5, ← h3] at h1
      simp only [← hT] at h1
      rw [← h4, hμ', hν', Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_ofReal hc'0.le,
        Complex.real_smul, Complex.real_smul] at h1
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      rw [integral_const_mul, Complex.ofReal_div, div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ hcc])
    (fun _ => sgn ℝ s) (fun _ => by cases s <;> simp [sgn])
  rw [← hsgn, ContinuousAddEquiv.symm_apply_apply] at key
  have hcc : ((c' / c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hc'0 hc0).ne'
  refine mul_left_cancel₀ hcc ?_
  rw [key, ← Complex.ofReal_mul, hcdef, hc'def, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hl : 0 < |lam v| := abs_pos.2 (hlam v)
  rw [Real.rpow_sub hl, Real.rpow_natCast, Real.sqrt_eq_rpow, mul_pow]
  have : 0 < |lam v| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl _
  field_simp
end GlobalTheory.GaussMean.RealDensityCc
