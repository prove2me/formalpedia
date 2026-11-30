-- Prove2me | solution 1 for EthierKurtz.SMI.brownian_fidi_growth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:47:52.477527+00:00
-- url     : https://prove2.me/submissions/6384cb84-f019-4ec5-a302-46076dde5dc3

import Mathlib
import Theorems.hex_50.hex_61.Thm_ProbabilityTheory_isBrownianReal_brownian_avram
import Theorems.hex_d5.hex_e6.Thm_ProbabilityTheory_IsPreBrownianReal_isBrownianReal_mk_avram

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.BrownianFidiGrowthAux

lemma growth : ∀ᵐ ω ∂(gaussianLimit), Continuous (fun t => brownian t ω) ∧ brownian 0 ω = 0 ∧
    Tendsto (fun t : ℝ≥0 => brownian t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0) := by
  have hB := isBrownianReal_brownian_avram
  have hinv := hB.toIsPreBrownianReal.inv
  have hY := IsPreBrownianReal.isBrownianReal_mk_avram _ hinv
  have hmod := hinv.exists_continuous_modification.choose_spec.2.1
  have hD := ae_all_iff.2 fun n => hmod (TopologicalSpace.denseSeq ℝ≥0 n)
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, hY.cont, hY.eval_zero_ae_eq_zero, hD]
    with ω h1 h2 h3 h4 h5
  refine ⟨h1, h2, ?_⟩
  have heq : Set.EqOn (fun s => IsPreBrownianReal.mk _ hinv s ω)
      (fun s : ℝ≥0 => (s : ℝ) * brownian (1 / s) ω) (Set.Ioi 0) := by
    apply Set.EqOn.of_subset_closure (s := Set.Ioi 0 ∩ Set.range (TopologicalSpace.denseSeq ℝ≥0))
    · rintro s ⟨-, n, rfl⟩
      exact h5 n
    · exact h3.continuousOn
    · refine ContinuousOn.mul (by fun_prop) ?_
      exact h1.comp_continuousOn
        (ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt hx))
    · exact Set.inter_subset_left
    · exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioi
  have hlim : Tendsto (fun u : ℝ≥0 => IsPreBrownianReal.mk _ hinv u⁻¹ ω) atTop (𝓝 0) := by
    have := h3.tendsto 0
    rw [h4] at this
    exact this.comp tendsto_inv_atTop_zero
  have hlim2 : Tendsto (fun u : ℝ≥0 => brownian u ω / u) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have := heq (show u⁻¹ ∈ Set.Ioi 0 from inv_pos.2 hu)
    simp only at this
    rw [this]
    simp [div_eq_inv_mul]
  have hlim3 : Tendsto (fun u : ℝ≥0 => |brownian u ω / u|) atTop (𝓝 0) := by
    simpa using hlim2.abs
  apply squeeze_zero_norm' _ hlim3
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + u) ^ 2),
    abs_of_pos hu']
  apply div_le_div_of_nonneg_left (abs_nonneg _) hu'
  nlinarith

lemma fidi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (v : ℝ) (hv : 0 ≤ v) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ t, W t =ᵐ[P] fun ω => √v * X t ω)
    (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0) :
    P.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)) := by
  have hP := hX.isGaussianProcess.isProbabilityMeasure
  have hae : (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =ᵐ[P]
      (fun ω => WithLp.toLp 2 (fun i : ι => √v * X (t i) ω)) := by
    have : ∀ᵐ ω ∂P, ∀ i, W (t i) ω = √v * X (t i) ω := ae_all_iff.2 fun i => hW (t i)
    filter_upwards [this] with ω hω
    simp [hω]
  rw [Measure.map_congr hae]
  have hZ : IsGaussianProcess (fun i ω => √v * X (t i) ω) P :=
    (hX.isGaussianProcess.comp_right t).smul (fun _ => √v)
  have hlaw : HasGaussianLaw (fun ω => (fun i => √v * X (t i) ω)) P := by
    have h1 := hZ.hasGaussianLaw Finset.univ
    let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
      { toFun x i := x ⟨i, Finset.mem_univ i⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp }
    have h2 := h1.map L
    exact h2
  have hlaw2 : HasGaussianLaw (fun ω => WithLp.toLp 2 (fun i : ι => √v * X (t i) ω)) P :=
    hlaw.toLp_pi 2
  have := hlaw2.isGaussian_map
  have hmeas : AEMeasurable (fun ω => WithLp.toLp 2 (fun i : ι => √v * X (t i) ω)) P :=
    hlaw2.aemeasurable
  let I : Finset ℝ≥0 := Finset.univ.image t
  have hS : (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)).PosSemidef := by
    have h := ((BrownianReal.posSemidef_covMatrix I).submatrix
      (fun i : ι => (⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ : I))).smul hv
    convert h using 1
    ext i j
    simp [BrownianReal.covMatrix]
  apply IsGaussian.ext
  · simp only [integral_id_multivariateGaussian']
    rw [integral_map hmeas (by fun_prop)]
    ext i
    simp only [PiLp.zero_apply, id]
    change (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) (∫ ω, _ ∂P) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hlaw2.integrable]
    simp [integral_const_mul, hX.integral_eval]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map, covarianceBilin_multivariateGaussian hS]
    · have hc (k : ι) : (fun u => inner ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis k) u) ∘
          (fun ω => WithLp.toLp 2 fun i => √v * X (t i) ω) = fun ω => √v * X (t k) ω := by
        ext; simp [PiLp.inner_apply]
      rw [hc, hc, covariance_const_mul_left, covariance_const_mul_right, hX.covariance_eval]
      have hv' : √v * √v = v := Real.mul_self_sqrt hv
      simp [Matrix.mulVec, dotProduct]
      rw [← mul_assoc, hv']
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact hmeas
    · exact IsGaussian.memLp_two_id

lemma measurable_brownian (t : ℝ≥0) : Measurable (brownian t) := by
  unfold brownian IsPreBrownianReal.mk
  exact isPreBrownianReal_preBrownian.exists_continuous_modification.choose_spec.1 t

end EthierKurtz.SMI.BrownianFidiGrowthAux

open EthierKurtz.SMI.BrownianFidiGrowthAux in
theorem solution (v : ℝ) (hv : 0 ≤ v) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ t, Measurable (W t)) ∧
      (∀ ω, Continuous (fun t => W t ω)) ∧ (∀ ω, W 0 ω = 0) ∧
      (∀ ω, Tendsto (fun t : ℝ≥0 => W t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)) := by
  classical
  have hB := isBrownianReal_brownian_avram
  have hP : IsProbabilityMeasure (gaussianLimit : Measure (ℝ≥0 → ℝ)) :=
    hB.isGaussianProcess.isProbabilityMeasure
  let N := toMeasurable gaussianLimit {ω | ¬ (Continuous (fun t => brownian t ω) ∧
    brownian 0 ω = 0 ∧ Tendsto (fun t : ℝ≥0 => brownian t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))}
  have hN0 : gaussianLimit N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 growth
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hG : ∀ ω, ω ∉ N → (Continuous (fun t => brownian t ω) ∧
      brownian 0 ω = 0 ∧ Tendsto (fun t : ℝ≥0 => brownian t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) :=
    fun ω hω => by_contra fun h => hω (subset_toMeasurable _ _ h)
  let W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => if ω ∈ N then 0 else √v * brownian t ω
  refine ⟨ℝ≥0 → ℝ, inferInstance, gaussianLimit, W, hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Measurable.ite hNm measurable_const (measurable_const.mul (measurable_brownian t))
  · intro ω
    by_cases h : ω ∈ N
    · simp only [W, h, if_true]
      exact continuous_const
    · simp only [W, h, if_false]
      exact continuous_const.mul (hG ω h).1
  · intro ω
    by_cases h : ω ∈ N
    · simp [W, h]
    · simp [W, h, (hG ω h).2.1]
  · intro ω
    by_cases h : ω ∈ N
    · simp [W, h]
    · simp only [W, h, if_false]
      have := (hG ω h).2.2.const_mul (√v)
      simpa [mul_div_assoc] using this
  · intro ι _ _ t
    refine fidi hB.toIsPreBrownianReal v hv W (fun s => ?_) ι t
    have : ∀ᵐ ω ∂gaussianLimit, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with ω hω
    simp [W, hω]
