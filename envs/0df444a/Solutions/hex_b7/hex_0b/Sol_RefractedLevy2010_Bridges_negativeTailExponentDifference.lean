-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeTailExponentDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:40:56.674118+00:00
-- url     : https://prove2.me/submissions/498fbc88-0f08-4145-b6a0-5270ce5962bd

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Theorems.hex_9e.hex_69.Thm_RefractedLevy2010_Bridges_negativeTailWeightedTonelli

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (r θ : ℝ) (hr : 0<r) (ht : r≤θ) :
    let g (y : ℝ) := (Real.exp (-r*y)-Real.exp (-θ*y))*(X.ν (Iio (-y))).toReal
    IntegrableOn g (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),g y) = X.ψ θ/θ-X.ψ r/r-X.σ^2/2*(θ-r) := by
  intro g
  let ν := X.ν
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  have hθ : 0 < θ := hr.trans_le ht
  have hFin (y : ℝ) (hy : 0<y) : ν (Iio (-y))<⊤ := by
    refine (measure_mono (show Iio (-y) ⊆ {z : ℝ | y ≤ |z|} from fun z hz => ?_)).trans_lt
      (hν.measure_setOf_abs_ge_lt_top hy)
    have H : z < -y := hz
    rw [mem_setOf_eq,abs_of_neg (H.trans (neg_neg_of_pos hy))]
    linarith
  let B (s z : ℝ) := Real.exp (s*z)-1 - s*z*(Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) z
  have hNeg : ∀ᵐ z ∂ν,z < 0 := by
    rw [ae_iff,show {z : ℝ | ¬ z < 0} = Ici 0 from by ext z; simp]
    exact X.ν_Ici
  have hνr : ν.restrict (Iio 0)=ν := Measure.restrict_eq_self_of_ae_mem hNeg
  have hB (s : ℝ) (hs : 0 ≤ s) : Integrable (B s) ν := by
    rw [← hνr]
    exact levy_compensated_jump_integrable_nonneg X s hs
  let f (y : ℝ) := Real.exp (-r*y)-Real.exp (-θ*y)
  have hExp (s : ℝ) : Continuous (fun y : ℝ => Real.exp (-s*y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hf : Continuous f := (hExp r).sub (hExp θ)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hInner (z : ℝ) (hz : z < 0) :
      (∫ y in Ioo (0:ℝ) (-z),f y) = B θ z/θ-B r z/r := by
    have H (s : ℝ) (hs : 0 < s) : (∫ y in (0:ℝ)..(-z),Real.exp (-s*y)) =
        (1-Real.exp (s*z))/s := by
      have hS : 0 < -z := neg_pos.mpr hz
      have H₁ (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-s*y)/(-s)) (Real.exp (-s*y)) y := by
        simpa only [id_eq,mul_one,mul_div_cancel_right₀ _ (neg_ne_zero.mpr hs.ne')] using
          (((hasDerivAt_id y).const_mul (-s)).exp.div_const (-s))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => H₁ y)
        ((hExp s).intervalIntegrable 0 (-z))]
      simp only [mul_zero,Real.exp_zero,neg_mul_neg]
      field_simp
      ring
    have he : (∫ y in Ioo (0:ℝ) (-z),f y) = ∫ y in (0:ℝ)..(-z),f y := by
      rw [intervalIntegral.integral_of_le (neg_nonneg.mpr hz.le),integral_Ioc_eq_integral_Ioo]
    rw [he]
    change (∫ y in (0:ℝ)..(-z),Real.exp (-r*y)-Real.exp (-θ*y))=_
    rw [intervalIntegral.integral_sub ((hExp r).intervalIntegrable 0 (-z))
      ((hExp θ).intervalIntegrable 0 (-z)),H r hr,H θ hθ]
    dsimp [B]
    field_simp
    ring
  have hE : (fun z => ∫ y in Ioo (0:ℝ) (-z),f y) =ᵐ[ν] fun z => B θ z/θ-B r z/r :=
    hNeg.mono fun z hz => hInner z hz
  have hJ : Integrable (fun z => ∫ y in Ioo (0:ℝ) (-z),f y) ν :=
    (((hB θ hθ.le).div_const θ).sub ((hB r hr.le).div_const r)).congr hE.symm
  obtain ⟨hI,hT⟩ := Bridges.negativeTailWeightedTonelli ν X.ν_Ici hFin f hf.measurable
    (fun y hy => sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht hy.le])))
    (fun a ha => (hi 0 a).1.mono_set Ioo_subset_Ioc_self) hJ
  refine ⟨hI,?_⟩
  change (∫ y in Ioi (0:ℝ),f y*(ν (Iio (-y))).toReal)=_
  rw [hT,integral_congr_ae hE,integral_sub ((hB θ hθ.le).div_const θ) ((hB r hr.le).div_const r)]
  simp_rw [div_eq_mul_inv,integral_mul_const]
  have hψ (s : ℝ) : X.ψ s = X.c*s+X.σ^2*s^2/2+(∫ z,B s z ∂ν) := by
    change X.c*s+X.σ^2*s^2/2+(∫ z,B s z ∂ν.restrict (Iio 0))=_
    rw [hνr]
  rw [hψ r,hψ θ]
  field_simp
  ring
