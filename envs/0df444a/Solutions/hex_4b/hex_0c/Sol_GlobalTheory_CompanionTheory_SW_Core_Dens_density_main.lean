-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.density_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:13.209872+00:00
-- url     : https://prove2.me/submissions/87deb8ca-0d83-4275-bcdf-1760bc2c5f25

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_2a.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DenominatorPowerSummableStatement
import Definitions.hex_dd.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierCoefficientGrowthBoundStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_0f.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PositiveDefiniteDensityStatement
import Definitions.hex_09.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariant
import Theorems.hex_e6.hex_05.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_setL_isCompact
import Theorems.hex_62.hex_22.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_setL_isOpen
import Theorems.hex_95.hex_ea.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_indL_SB
import Theorems.hex_e0.hex_c3.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_integrable_of_periodic
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5f.hex_eb.Thm_GlobalTheory_T_adeles_self_dual
import Theorems.hex_80.hex_24.Thm_GlobalTheory_T_fourier_coefficient_growth_bound
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
import Theorems.hex_03.hex_e0.Thm_GlobalTheory_T_positive_definite_density
import Theorems.hex_3e.hex_e4.Thm_GlobalTheory_T_weil_operator_integral_invariance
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
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Dens
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Dens
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F)), lf.IsAddHaarMeasure → lf (Oh F) = 1 → ∀ ψ : AddChar (A F) ℂ, IsStdChar F ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → 3 ≤ M → ∀ a : ℕ, 0 < a → ∃ Df : A F → ℝ, Continuous Df ∧ (∀ y, 0 ≤ Df y) ∧ (∀ U : Set (A F), MeasurableSet U → (Measure.pi fun _ : ι => lf) {x | (∀ i, (a : A F) * x i ∈ Oh F) ∧ qf (hf F) (Bf B) x ∈ U} = ∫⁻ y in U, ENNReal.ofReal (Df y) ∂lf) ∧ Integrable (fstar ψ (hf F) (Bf B) (muF B lf) (indL a)) lf ∧ ∀ z : A F, ∫ y, fstar ψ (hf F) (Bf B) (muF B lf) (indL a) y * ψ (-z * y) ∂lf = ((kap F ^ (2 * M - 2) * (Real.sqrt |((Algebra.norm ℚ B.det : ℚ) : ℝ)|)⁻¹ * Df z : ℝ) : ℂ) := by
  intro F _ _ _ _ lf hlf h1 ψ hψ ι _ _ M B ρ P hQ hM a ha
  haveI := hlf
  obtain ⟨hLC, hSC, hT2, hOc, hOo, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  haveI := hLC
  haveI := hSC
  haveI := hT2
  have hQ' : QSetup M B ρ P := hQ
  obtain ⟨hTR, hcard, hsym, hdet, -⟩ := hQ
  have hψc : Continuous ψ := hψ.1
  let L : Set (ι → A F) := {x | ∀ i, (a : A F) * x i ∈ Oh F}
  have hLm : MeasurableSet L := (setL_isOpen (F := F) ι a).measurableSet
  let μ0 : Measure (ι → A F) := Measure.pi fun _ => lf
  haveI : IsFiniteMeasureOnCompacts μ0 := inferInstance
  let q : (ι → A F) → A F := qf (hf F) (Bf B)
  have hqc : Continuous q := by
    refine continuous_const.mul ?_
    exact Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
  let m : Measure (A F) := (μ0.restrict L).map q
  have mU : ∀ U : Set (A F), MeasurableSet U → m U = μ0 {x | (∀ i, (a : A F) * x i ∈ Oh F) ∧ q x ∈ U} := by
    intro U hU
    rw [Measure.map_apply hqc.measurable hU, Measure.restrict_apply (hqc.measurable hU)]
    congr 1
    ext x
    exact and_comm
  have hLfin : μ0 L < ⊤ := (setL_isCompact (F := F) ι ha).measure_lt_top
  haveI hmfin : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [mU _ MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono fun x hx => hx.1) hLfin
  let s : ℝ := Real.sqrt |((Algebra.norm ℚ B.det : ℚ) : ℝ)|
  have hs0 : 0 < s := by
    refine Real.sqrt_pos.2 (abs_pos.2 ?_)
    exact_mod_cast (Algebra.norm_ne_zero_iff.2 hdet)
  have hk0 : 0 < kap F := by
    refine inv_pos.2 (Real.sqrt_pos.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero F
  let c : ℝ := kap F ^ Fintype.card ι * s⁻¹
  have hc0 : 0 < c := by positivity
  let fs : A F → ℂ := fstar ψ (hf F) (Bf B) (muF B lf) (indL a)
  let mh : A F → ℂ := fun y => ∫ x, ψ (x * y) ∂m
  have hfst : ∀ y, fs y = (c : ℂ) * mh y := by
    intro y
    have hcm : Continuous fun x : A F => ψ (x * y) := hψc.comp (continuous_id.mul continuous_const)
    simp only [fs, mh, fstar, muF]
    rw [integral_smul_measure, integral_map hqc.aemeasurable hcm.aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hc0.le, Complex.real_smul]
    congr 1
    rw [← integral_indicator hLm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ L
    · rw [Set.indicator_of_mem hu]
      simp only [opU, indL]
      rw [Set.indicator_of_mem hu, mul_one, mul_comm y]
    · rw [Set.indicator_of_notMem hu]
      simp only [opU, indL]
      rw [Set.indicator_of_notMem hu, mul_zero]
  have hint : Integrable fs lf := by
    obtain ⟨N, hN, hper⟩ := GlobalTheory.T.weil_operator_integral_invariance F lf hlf h1 ψ hψ ι M B ρ P hQ' (indL a) (indL_SB ι ha)
    obtain ⟨C, hC⟩ := GlobalTheory.T.fourier_coefficient_growth_bound F lf hlf h1 ψ hψ ι M B ρ P hQ' (indL a) (indL_SB ι ha)
    exact integrable_of_periodic lf hlf h1 fs hN (fun x hx y => (hper x hx).2 y) hM hC
  have hmh : mh = fun y => ((c : ℂ))⁻¹ * fs y := by
    funext y
    rw [hfst y, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hc0.ne'), one_mul]
  have hint' : Integrable mh lf := by
    rw [hmh]; exact hint.const_mul _
  have hint'' : Integrable mh (ENNReal.ofReal (kap F) • lf) :=
    hint'.smul_measure ENNReal.ofReal_ne_top
  obtain ⟨D, hDc, hD0, hDe, hDm⟩ := GlobalTheory.T.positive_definite_density (A F) (fun x y => ψ (x * y)) _
    (GlobalTheory.T.adeles_self_dual F lf hlf h1 ψ hψ) m hmfin hint''
  refine ⟨fun y => kap F * D y, continuous_const.mul hDc, fun y => mul_nonneg hk0.le (hD0 y), ?_, hint, ?_⟩
  · intro U hU
    have e1 := hDm U hU
    rw [mU U hU] at e1
    show μ0 _ = _
    rw [e1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul hk0.le]
  · intro z
    have e2 := hDe z
    rw [integral_smul_measure, ENNReal.toReal_ofReal hk0.le, Complex.real_smul] at e2
    have e3 : ∫ y, fs y * ψ (-z * y) ∂lf = (c : ℂ) * ∫ y, mh y * ψ (-z * y) ∂lf := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hfst y]; ring
    show ∫ y, fs y * ψ (-z * y) ∂lf = _
    rw [e3]
    have e4 : (c : ℂ) = ((kap F ^ (2 * M - 2) * s⁻¹ * kap F * kap F : ℝ) : ℂ) := by
      have : kap F ^ (2 * M) = kap F ^ (2 * M - 2) * kap F * kap F := by
        rw [mul_assoc, ← pow_two, ← pow_add]; congr 1; omega
      simp only [c, hcard, this]
      push_cast; ring
    have e5 : (((kap F ^ (2 * M - 2) * s⁻¹ * (kap F * D z)) : ℝ) : ℂ) =
        ((kap F ^ (2 * M - 2) * s⁻¹ * kap F : ℝ) : ℂ) * (D z : ℂ) := by
      push_cast; ring
    show _ = (((kap F ^ (2 * M - 2) * s⁻¹ * (kap F * D z)) : ℝ) : ℂ)
    rw [e5, e2, e4]
    push_cast
    ring
end GlobalTheory.CompanionTheory.SW.Core.Dens
