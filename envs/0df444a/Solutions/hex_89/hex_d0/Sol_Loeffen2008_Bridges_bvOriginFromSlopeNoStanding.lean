-- Prove2me | solution 1 for Loeffen2008.Bridges.bvOriginFromSlopeNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:36:55.927017+00:00
-- url     : https://prove2.me/submissions/6f9afa2d-4081-4582-9128-e5903dd669ad

import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_5a.hex_46.Thm_AvramDividend_Classical_bv_exponential_jump_integrable_nonneg
import Theorems.hex_f5.hex_00.Thm_AvramDividend_Classical_bv_truncated_negative_jump_integrable
import Theorems.hex_dd.hex_f1.Thm_AvramDividend_Classical_bv_laplace_exponent_rearrangement_of_integrable
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (hb : X.BoundedVariation)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    X.drift * W 0 = 1 := by
  have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hb,Or.inl h⟩)
  let μ := X.ν.restrict (Iio (0:ℝ))
  have hQ : Integrable (fun z : ℝ => min 1 (z^2)) X.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 X.ν_integrable⟩
    intro z; positivity
  have hSmall : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) X.ν := by
    exact ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => abs_nonneg z))).2 hb.2⟩
  have hDom : Integrable (fun z : ℝ => min 1 |z|) μ := by
    have HI := (hSmall.integrable_indicator measurableSet_Ioo).add hQ
    apply HI.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with z hz0
    have hz : z < 0 := hz0
    change ‖min 1 |z|‖ ≤ (Ioo (-1 : ℝ) 0).indicator (fun z => |z|) z + min 1 (z^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases h : -1 < z
    · rw [indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 0 from ⟨h,hz⟩)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
    · have h' : (1 : ℝ) ≤ |z| := by rw [abs_of_neg hz]; linarith
      have hh : (1 : ℝ) ≤ z^2 := by nlinarith
      rw [min_eq_left h',min_eq_left hh,indicator_of_notMem (fun hz' => h hz'.1),zero_add]
  let F (θ z : ℝ) := (1-Real.exp (θ*z))/θ
  have fB (θ z : ℝ) (hθ : 0 < θ) (hz : z < 0) : 0 ≤ F θ z ∧ F θ z ≤ 1/θ ∧ F θ z ≤ |z| := by
    have hE : Real.exp (θ*z) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hθ.le hz.le)
    refine ⟨div_nonneg (sub_nonneg.mpr hE) hθ.le,
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (θ*z)]) hθ.le,?_⟩
    apply (div_le_iff₀ hθ).mpr
    rw [abs_of_neg hz]
    linarith [Real.add_one_le_exp (θ*z)]
  have hInt : Tendsto (fun θ : ℝ => ∫ z, F θ z ∂μ) atTop (𝓝 0) := by
    have hzero : (∫ _ : ℝ, (0:ℝ) ∂μ) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => min 1 |z|)
      ?_ ?_ hDom ?_
    · exact Eventually.of_forall (fun θ => by dsimp [F]; fun_prop)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with θ hθ
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      have hθ0 := zero_lt_one.trans_le hθ
      obtain ⟨h0,h1,h2⟩ := fB θ z hθ0 hz
      rw [Real.norm_eq_abs,abs_of_nonneg h0]
      exact le_min (h1.trans ((div_le_iff₀ hθ0).mpr (by simpa using hθ))) h2
    · filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
        exact (fB θ z hθ hz).1
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
        simpa only [one_div] using (fB θ z hθ hz).2.1
  have hSlope : Tendsto (fun θ => X.ψ θ / θ) atTop (𝓝 X.drift) := by
    have h : Tendsto (fun θ : ℝ => X.drift - ∫ z, F θ z ∂μ) atTop (𝓝 (X.drift-0)) :=
      tendsto_const_nhds.sub hInt
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
    have hExp := bv_exponential_jump_integrable_nonneg X hb θ hθ.le
    have hK := bv_truncated_negative_jump_integrable X hb
    have hComp : IntegrableOn (fun z : ℝ => θ * z * (Ioo (-1:ℝ) 1).indicator 1 z)
        (Iio (0:ℝ)) X.ν := by
      change Integrable _ (X.ν.restrict (Iio 0))
      convert hK.integrable.const_mul θ using 1
      funext y
      simp [mul_assoc]
      left
      left
      rfl
    have hψ := bv_laplace_exponent_rearrangement_of_integrable X hb θ hExp hComp
    have hSign : (∫ z, F θ z ∂μ) = -(∫ z in Iio (0:ℝ), (Real.exp (θ*z)-1) ∂X.ν) / θ := by
      simp only [F,integral_div]
      congr 1
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)
    rw [hψ,hSign]
    field_simp
    ring
  have hScale : Kyprianou.Ch09.B1.IsScale X.ψ q W := by
    refine ⟨hW.1,hW.2.1,hW.2.2.1,?_⟩
    intro θ hθ hqθ
    have h := hW.2.2.2.2 θ hθ (sub_pos.mp hqθ)
    constructor
    · change Integrable _ (volume.restrict (Ici (0:ℝ)))
      rw [← restrict_Ioi_eq_restrict_Ici]
      simpa only [IntegrableOn,neg_mul] using h.1
    · simpa only [neg_mul,restrict_Ioi_eq_restrict_Ici] using h.2
  have h0 := Kyprianou.Ch09.B1.sourceScaleOriginFromAsymptoticSlopeV1
    X.ψ q X.drift W hd hScale hW.2.2.2.1 hSlope
  rw [h0,one_div,mul_inv_cancel₀ hd.ne']
