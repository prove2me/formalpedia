-- Prove2me | solution 1 for Loeffen2008.Bridges.bvResidualRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:42:16.10688+00:00
-- url     : https://prove2.me/submissions/d28a8b59-3913-4618-a874-dc0d09560a56

import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hb : X.BoundedVariation) (q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x > 0, ContinuousWithinAt (fun t => X.generator W t-q*W t) (Ici x) x := by
  classical
  have hm : Measurable W := by
    convert hW.2.2.1.measurable_piecewise (g := fun _ : ℝ => (0:ℝ))
      continuousOn_const measurableSet_Ici using 1
    ext x
    by_cases h : 0 ≤ x
    · simp [Set.piecewise,h]
    · simp [Set.piecewise,h,hW.1 x (lt_of_not_ge h)]
  have hDcont : ContinuousOn (deriv W) (Ioi 0) :=
    (hreg.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn
  have hWright (y : ℝ) : ContinuousWithinAt W (Ici y) y := by
    rcases lt_trichotomy y 0 with hn | rfl | hp
    · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with z hz
      exact hW.1 z hz
    · exact hW.2.2.1 0 (mem_Ici.mpr le_rfl)
    · exact (hW.2.2.1 y (mem_Ici.mpr hp.le)).mono (fun _ hz => hp.le.trans (mem_Ici.mp hz))
  have hQ : Integrable (fun z : ℝ => min 1 (z^2)) X.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 X.ν_integrable⟩
    intro z; positivity
  have H : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) X.ν := by
    exact ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => abs_nonneg z))).2 hb.2⟩
  have hLinear : IntegrableOn (fun z : ℝ => min 1 |z|) (Iio (0 : ℝ)) X.ν := by
    have HI := (H.integrable_indicator measurableSet_Ioo).add hQ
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
  intro x hx
  let J := SpectrallyNegativeLevy.generatorIntegrand W
  let ν := X.ν.restrict (Iio (0:ℝ))
  have hD : ContinuousWithinAt (deriv W) (Ici x) x :=
    (hDcont x hx).mono (fun _ hz => hx.trans_le (mem_Ici.mp hz))
  obtain ⟨C,hC,hbnd⟩ := Noba2018.Periodic.generator_integrand_negative_compact_envelope
    W hW.1 hW.2.2.1 x (x+1) hx (by linarith) hreg 1 (Or.inl rfl) (by omega)
  have hcJ (z : ℝ) : ContinuousWithinAt (fun u => J u z) (Ici x) x := by
    have hShift : ContinuousWithinAt (fun u : ℝ => u + z) (Ici x) x :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hh : ContinuousWithinAt (fun u => W (u+z)) (Ici x) x :=
      (hWright (x+z)).comp_of_eq hShift
        (fun u hu => mem_Ici.mpr (by linarith [mem_Ici.mp hu])) rfl
    exact (hh.sub (hWright x)).sub
      ((hD.mul continuousWithinAt_const).mul continuousWithinAt_const)
  have hIm : ContinuousWithinAt (fun t => ∫ z,J t z ∂ν) (Ici x) x := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => C*min 1 |z|)
    · exact Eventually.of_forall (fun t => by
        apply Measurable.aestronglyMeasurable
        unfold J SpectrallyNegativeLevy.generatorIntegrand
        have hcut : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
        fun_prop)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show x < x+1 by linarith))]
        with t ht ht'
      filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with z hz
      exact (by simpa only [pow_one] using hbnd t ⟨ht,(mem_Iio.mp ht').le⟩ z hz)
    · exact hLinear.const_mul C
    · exact Eventually.of_forall hcJ
  have E : (fun t => X.generator W t-q*W t) =
      (fun t => X.c*deriv W t + (∫ z,J t z ∂ν)-q*W t) := by
    funext t
    simp [SpectrallyNegativeLevy.generator,hb.1,ν,J]
  rw [E]
  exact ((continuousWithinAt_const.mul hD).add hIm).sub
      (continuousWithinAt_const.mul (hWright x))
