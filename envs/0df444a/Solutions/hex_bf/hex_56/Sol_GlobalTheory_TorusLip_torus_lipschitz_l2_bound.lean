-- Prove2me | solution 1 for GlobalTheory.TorusLip.torus_lipschitz_l2_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:10.100788+00:00
-- url     : https://prove2.me/submissions/beba36e4-bca6-49ac-8fda-36cbf2e251cc

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
import Theorems.hex_07.hex_c5.Thm_GlobalTheory_TorusLip_sq_integral_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.TorusLip
namespace GlobalTheory.TorusLip
theorem _root_.solution {G ι : Type} [Fintype ι] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [SFinite μ] (β : G → ℝ) (hβ : Measurable β) (hβ0 : ∀ g, 0 ≤ β g)
    (Φ : ι → ℝ → G → ℂ) (hΦ : ∀ i, Continuous fun p : ℝ × G => Φ i p.1 p.2) (D : G → ℂ) (M s : ℝ) (hM : 0 ≤ M)
    (hs : |s| ≤ 1) (B : ι → ℝ)
    (hD : ∀ g, ∃ y : ι → ℝ, ∑ i, y i ^ 2 ≤ M ∧ D g = ∫ t in (0:ℝ)..s, ∑ i, (y i : ℂ) * Φ i t g)
    (hB : ∀ i t, |t| ≤ 1 → Integrable (fun g => β g * ‖Φ i t g‖ ^ 2) μ ∧ ∫ g, β g * ‖Φ i t g‖ ^ 2 ∂μ ≤ B i) :
    ∫ g, β g * ‖D g‖ ^ 2 ∂μ ≤ M * s ^ 2 * ∑ i, B i := by
  set q : ι → G → ℝ := fun i g => ∫ u in (0:ℝ)..1, β g * ‖Φ i (s * u) g‖ ^ 2 with hqdef
  have hΦc : ∀ i g, Continuous fun u : ℝ => Φ i (s * u) g := fun i g =>
    (hΦ i).comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hpt : ∀ g, β g * ‖D g‖ ^ 2 ≤ M * s ^ 2 * ∑ i, q i g := by
    intro g
    obtain ⟨y, hy, hDg⟩ := hD g
    set F : ℝ → ℂ := fun t => ∑ i, (y i : ℂ) * Φ i t g with hF
    have hFc : Continuous F := continuous_finset_sum _ (fun i _ =>
      continuous_const.mul ((hΦ i).comp (continuous_id.prodMk continuous_const)))
    have hFs : Continuous fun u : ℝ => F (s * u) := hFc.comp (continuous_const.mul continuous_id)
    have hD' : D g = s • ∫ u in (0:ℝ)..1, F (s * u) := by
      rw [hDg, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
    have h1 : ‖D g‖ ^ 2 ≤ s ^ 2 * ∫ u in (0:ℝ)..1, ‖F (s * u)‖ ^ 2 := by
      have hn : ‖∫ u in (0:ℝ)..1, F (s * u)‖ ≤ ∫ u in (0:ℝ)..1, ‖F (s * u)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hcs := sq_integral_le (r := fun u => ‖F (s * u)‖) hFs.norm
      rw [hD', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
    have h2 : ∀ u, ‖F (s * u)‖ ^ 2 ≤ M * ∑ i, ‖Φ i (s * u) g‖ ^ 2 := by
      intro u
      have a1 : ‖F (s * u)‖ ≤ ∑ i, |y i| * ‖Φ i (s * u) g‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |y i|) (fun i => ‖Φ i (s * u) g‖)
      simp only [sq_abs] at a2
      have a3 : 0 ≤ ∑ i, ‖Φ i (s * u) g‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      calc ‖F (s * u)‖ ^ 2 ≤ (∑ i, |y i| * ‖Φ i (s * u) g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
        _ ≤ (∑ i, y i ^ 2) * ∑ i, ‖Φ i (s * u) g‖ ^ 2 := a2
        _ ≤ M * ∑ i, ‖Φ i (s * u) g‖ ^ 2 := mul_le_mul_of_nonneg_right hy a3
    have h3 : ∫ u in (0:ℝ)..1, ‖F (s * u)‖ ^ 2 ≤ ∫ u in (0:ℝ)..1, M * ∑ i, ‖Φ i (s * u) g‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one ((hFs.norm.pow 2).intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_finset_sum _ (fun i _ => ((hΦc i g).norm.pow 2)))).intervalIntegrable 0 1)
        (fun u _ => h2 u)
    have h4 : ∫ u in (0:ℝ)..1, M * ∑ i, ‖Φ i (s * u) g‖ ^ 2 =
        M * ∑ i, ∫ u in (0:ℝ)..1, ‖Φ i (s * u) g‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum (f := fun i u => ‖Φ i (s * u) g‖ ^ 2)
          (fun i _ => ((hΦc i g).norm.pow 2).intervalIntegrable 0 1)]
    have h5 : ∑ i, q i g = β g * ∑ i, ∫ u in (0:ℝ)..1, ‖Φ i (s * u) g‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_const_mul _ _)
    rw [h5]
    have h6 : ‖D g‖ ^ 2 ≤ s ^ 2 * (M * ∑ i, ∫ u in (0:ℝ)..1, ‖Φ i (s * u) g‖ ^ 2) := by
      rw [← h4]; exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg s))
    calc β g * ‖D g‖ ^ 2 ≤ β g * (s ^ 2 * (M * ∑ i, ∫ u in (0:ℝ)..1, ‖Φ i (s * u) g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h6 (hβ0 g)
      _ = M * s ^ 2 * (β g * ∑ i, ∫ u in (0:ℝ)..1, ‖Φ i (s * u) g‖ ^ 2) := by ring
  have hsu : ∀ u ∈ Set.Icc (0:ℝ) 1, |s * u| ≤ 1 := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_nonneg s, hu.2, hu.1]
  haveI : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmem : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)), u ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1.le, hu.2⟩
  have hq : ∀ i, Integrable (q i) μ ∧ ∫ g, q i g ∂μ ≤ B i := by
    intro i
    set f : ℝ → G → ℝ := fun u g => β g * ‖Φ i (s * u) g‖ ^ 2 with hf
    have hmeas : Measurable (Function.uncurry f) := by
      have hc : Continuous fun p : ℝ × G => Φ i (s * p.1) p.2 :=
        (hΦ i).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      exact (hβ.comp measurable_snd).mul (hc.measurable.norm.pow_const 2)
    have hint : Integrable (Function.uncurry f)
        ((MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)).prod μ) := by
      rw [integrable_prod_iff hmeas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [hmem] with u hu
        exact (hB i (s * u) (hsu u hu)).1
      · refine (integrable_const (B i)).mono' hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
        filter_upwards [hmem] with u hu
        have e : ∫ g, ‖Function.uncurry f (u, g)‖ ∂μ = ∫ g, β g * ‖Φ i (s * u) g‖ ^ 2 ∂μ := by
          congr 1; funext g
          show ‖β g * ‖Φ i (s * u) g‖ ^ 2‖ = β g * ‖Φ i (s * u) g‖ ^ 2
          rw [Real.norm_eq_abs]
          exact abs_of_nonneg (mul_nonneg (hβ0 g) (sq_nonneg _))
        rw [e, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg (fun g => mul_nonneg (hβ0 g) (sq_nonneg _)))]
        exact (hB i (s * u) (hsu u hu)).2
    refine ⟨?_, ?_⟩
    · have e : q i = fun g => ∫ u, f u g ∂(MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1)) := by
        funext g
        show ∫ u in (0:ℝ)..1, β g * ‖Φ i (s * u) g‖ ^ 2 =
          ∫ u, β g * ‖Φ i (s * u) g‖ ^ 2 ∂(MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) 1))
        rw [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one]
      rw [e]; exact hint.integral_prod_right
    · have sw := MeasureTheory.intervalIntegral_integral_swap hint
      calc ∫ g, q i g ∂μ = ∫ u in (0:ℝ)..1, ∫ g, f u g ∂μ := sw.symm
        _ ≤ ∫ u in (0:ℝ)..1, B i := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact intervalIntegrable_iff.2 hint.integral_prod_left
          · exact intervalIntegrable_const
          · intro u hu; exact (hB i (s * u) (hsu u hu)).2
        _ = B i := by simp
  have hg_int : Integrable (fun g => M * s ^ 2 * ∑ i, q i g) μ :=
    (integrable_finset_sum _ (fun i _ => (hq i).1)).const_mul _
  calc ∫ g, β g * ‖D g‖ ^ 2 ∂μ ≤ ∫ g, M * s ^ 2 * ∑ i, q i g ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => mul_nonneg (hβ0 g) (sq_nonneg _)))
          hg_int (Filter.Eventually.of_forall hpt)
    _ = M * s ^ 2 * ∑ i, ∫ g, q i g ∂μ := by
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => (hq i).1)]
    _ ≤ M * s ^ 2 * ∑ i, B i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hq i).2)) (mul_nonneg hM (sq_nonneg s))
end GlobalTheory.TorusLip
