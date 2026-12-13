-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyTripletPhaseLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:14:32.605613+00:00
-- url     : https://prove2.me/submissions/1e116203-d090-4a13-be19-2115dc57fe45

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_59.hex_00.Thm_RefractedLevy2010_Bridges_positiveJumpPhase

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

private theorem smallImaginary (ξ y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 0) :
    (levyCompensatedIntegrand ξ y).im = ξ*|y|-Real.sin (ξ*|y|) := by
  have habs : |y| < 1 := by rw [abs_of_neg hy.2]; linarith [hy.1]
  rw [levyCompensatedIntegrand,if_pos habs,abs_of_neg hy.2]
  simp [Complex.exp_im,Complex.mul_im,Complex.mul_re]
  rw [show y*ξ = -(ξ * -y) by ring,Real.sin_neg]
  simp [mul_neg, Real.sin_neg]
  ring

private theorem largeImaginary (ξ y : ℝ) (hy : y ∈ Iic (-1 : ℝ)) :
    (levyCompensatedIntegrand ξ y).im = Real.sin (y*ξ) := by
  have hneg : y < 0 := hy.trans_lt (by norm_num)
  have habs : ¬ |y| < 1 := by rw [abs_of_neg hneg]; linarith [show y ≤ -1 from hy]
  simp [levyCompensatedIntegrand,habs,Complex.exp_im,Complex.mul_im,Complex.mul_re]

theorem solution (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hinf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂T.levyMeasure) = ⊤) :
    ∀ ξ > (0 : ℝ), Tendsto (fun t : ℝ =>
      ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).im) (𝓝[>] 0) atTop := by
  let ν := T.levyMeasure
  have hInt (ξ : ℝ) := integrable_levyCompensatedIntegrand T.levyMeasure_isLevyMeasure ξ
  intro ξ hξ
  let M := ν.real (Iic (-1 : ℝ))
  have hMi : IsFiniteMeasure (ν.restrict (Iic (-1 : ℝ))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    refine (measure_mono (show Iic (-1 : ℝ) ⊆ {x | 1 ≤ |x|} from fun y hy => ?_)).trans_lt
      (T.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top (by norm_num))
    exact (le_neg_of_le_neg hy).trans (neg_le_abs y)
  letI := hMi
  let f (t y : ℝ) := ξ*|y| - t*Real.sin (ξ*|y|/t)
  have hfs (t : ℝ) (ht : 0 < t) : Integrable (f t) (ν.restrict (Ioo (-1 : ℝ) 0)) := by
    refine (((hInt (ξ/t)).im.integrableOn).const_mul t).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := ν) (s := Ioo (-1 : ℝ) 0)] with y hy
    change t * (levyCompensatedIntegrand (ξ/t) y).im = f t y
    rw [smallImaginary _ _ hy]
    unfold f
    congr 1 <;> field_simp <;> ring
  have hSmall := RefractedLevy2010.Bridges.positiveJumpPhase (ν.restrict (Ioo (-1 : ℝ) 0)) ξ hξ hinf hfs
  have hbound (η : ℝ) : |∫ y in Iic (-1 : ℝ), (levyCompensatedIntegrand η y).im ∂ν| ≤ M := by
    have hH := norm_integral_le_integral_norm (μ := ν.restrict (Iic (-1 : ℝ)))
      (f := fun y => (levyCompensatedIntegrand η y).im)
    rw [Real.norm_eq_abs] at hH
    refine hH.trans ?_
    have hB : ∫ y in Iic (-1 : ℝ), ‖(levyCompensatedIntegrand η y).im‖ ∂ν ≤
        ∫ _y in Iic (-1 : ℝ), (1 : ℝ) ∂ν := by
      apply integral_mono_ae ((hInt η).im.norm.integrableOn) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Iic (μ := ν) (s := Iic (-1 : ℝ))] with y hy
      change ‖(levyCompensatedIntegrand η y).im‖ ≤ 1
      rw [Real.norm_eq_abs,largeImaginary _ _ hy]
      exact Real.abs_sin_le_one _
    simpa [M] using hB
  have hsplit (t : ℝ) (ht : 0 < t) :
      ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).im =
        T.drift*ξ + (∫ y in Ioo (-1 : ℝ) 0, f t y ∂ν) +
          t * (∫ y in Iic (-1 : ℝ), (levyCompensatedIntegrand (ξ/t) y).im ∂ν) := by
    unfold Kyprianou.Ch01.levyTripleExponent
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.add_im,Complex.sub_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one]
    have H : (∫ y, levyCompensatedIntegrand (ξ/t) y ∂T.levyMeasure).im =
        ∫ y, (levyCompensatedIntegrand (ξ/t) y).im ∂ν :=
      (integral_im (hInt (ξ/t))).symm
    rw [H]
    have hsupport : (∫ y, (levyCompensatedIntegrand (ξ/t) y).im ∂ν) =
        ∫ y in Iio (0 : ℝ), (levyCompensatedIntegrand (ξ/t) y).im ∂ν := by
      have he : ν.restrict (Iio (0 : ℝ)) = ν := by
        apply Measure.restrict_eq_self_of_ae_mem
        apply ae_iff.mpr
        rw [show {a : ℝ | a ∉ Iio (0 : ℝ)} = Ici (0 : ℝ) by ext a; simp]
        exact hneg
      rw [he]
    rw [hsupport,show Iio (0 : ℝ) = Ioo (-1 : ℝ) 0 ∪ Iic (-1 : ℝ) by
      ext y; simp only [mem_Iio,mem_Ioo,mem_Iic,mem_union]; constructor <;> intro H
      · exact if h : y ≤ -1 then Or.inr h else Or.inl ⟨lt_of_not_ge h,H⟩
      · rcases H with H|H
        · exact H.2
        · linarith]
    have hdj : Disjoint (Ioo (-1 : ℝ) 0) (Iic (-1 : ℝ)) :=
      disjoint_left.mpr fun y h1 h2 => h1.1.not_ge h2
    have hIt : Integrable (fun y => (levyCompensatedIntegrand (ξ/t) y).im) ν := (hInt (ξ/t)).im
    rw [setIntegral_union hdj measurableSet_Iic hIt.integrableOn hIt.integrableOn]
    have hsmall : t * (∫ y in Ioo (-1 : ℝ) 0, (levyCompensatedIntegrand (ξ/t) y).im ∂ν) =
        ∫ y in Ioo (-1 : ℝ) 0, f t y ∂ν := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      change t * (levyCompensatedIntegrand (ξ / t) y).im = f t y
      rw [smallImaginary _ _ hy]
      unfold f
      field_simp
    rw [mul_add,mul_add,hsmall]
    have htd : t * (1 * (T.drift * (ξ/t))) = T.drift*ξ := by
      field_simp
    rw [htd]
    ring
  have hRest : Tendsto (fun t : ℝ => t *
      (∫ y in Iic (-1 : ℝ), (levyCompensatedIntegrand (ξ/t) y).im ∂ν))
      (𝓝[>] 0) (𝓝 0) := by
    have HT : Tendsto (fun t : ℝ => |t| * M) (𝓝[>] 0) (𝓝 0) := by
      simpa only [abs_zero,zero_mul,id_eq] using
        ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id :
          Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).abs.mul_const M)
    apply squeeze_zero_norm' _ HT
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound (ξ/t)) (abs_nonneg t)
  apply tendsto_atTop.mpr
  intro R
  have h1 := (tendsto_atTop.mp hSmall) (R-T.drift*ξ+1)
  have h2 := hRest.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [h1,h2,self_mem_nhdsWithin] with t hT hH ht
  rw [hsplit t ht]
  linarith
