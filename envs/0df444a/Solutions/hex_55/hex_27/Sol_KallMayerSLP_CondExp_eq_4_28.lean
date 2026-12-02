-- Prove2me | solution 1 for KallMayerSLP.CondExp.eq_4_28
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:26.419096+00:00
-- url     : https://prove2.me/submissions/b124e927-8791-4c87-a9a2-8e0a28dd10a3

import Mathlib
import Definitions.hex_22.hex_a0.Def_KallMayerSLP_CondExp_IsQuantile
import Definitions.hex_aa.hex_cb.Def_KallMayerSLP_CondExp_condTailMean
import Theorems.hex_36.hex_86.Thm_KallMayerSLP_CondExp_eq_4_27

set_option autoImplicit false
open MeasureTheory ProbabilityTheory KallMayerSLP.CondExp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (hint : Integrable ϑ μ)
    (hF : Continuous fun z : ℝ => μ.real {ω | ϑ ω ≤ z}) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (ν : ℝ) (hν : IsQuantile μ ϑ α ν) :
    μ.real {ω | ϑ ω ≤ ν} = α ∧ μ.real {ω | ν ≤ ϑ ω} = 1 - α ∧
      condTailMean μ ϑ ν = ν + 1 / (1 - α) * ∫ ω, max (ϑ ω - ν) 0 ∂μ := by
  letI : IsProbabilityMeasure (μ.map ϑ) := μ.isProbabilityMeasure_map hϑ.aemeasurable
  have hFeq (z : ℝ) : cdf (μ.map ϑ) z = μ.real {ω | ϑ ω ≤ z} := by
    rw [cdf_eq_real, map_measureReal_apply hϑ measurableSet_Iic]
    rfl
  have hFc : Continuous (fun z : ℝ => cdf (μ.map ϑ) z) :=
    hF.congr (fun z => (hFeq z).symm)
  have hleft : Function.leftLim (cdf (μ.map ϑ)) ν = cdf (μ.map ϑ) ν :=
    hFc.continuousAt.continuousWithinAt.leftLim_eq
  have htailMeasure : (μ.map ϑ) (Set.Ici ν) = ENNReal.ofReal (1 - cdf (μ.map ϑ) ν) := by
    calc
      (μ.map ϑ) (Set.Ici ν) = (cdf (μ.map ϑ)).measure (Set.Ici ν) := by
        rw [measure_cdf]
      _ = ENNReal.ofReal (1 - cdf (μ.map ϑ) ν) := by
        rw [StieltjesFunction.measure_Ici _ (tendsto_cdf_atTop _) ν, hleft]
  have htail : μ.real {ω | ν ≤ ϑ ω} = 1 - μ.real {ω | ϑ ω ≤ ν} := by
    calc
      μ.real {ω | ν ≤ ϑ ω} = (μ.map ϑ).real (Set.Ici ν) :=
        (map_measureReal_apply hϑ measurableSet_Ici).symm
      _ = 1 - cdf (μ.map ϑ) ν := by
        rw [measureReal_def, htailMeasure,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one (μ.map ϑ) ν))]
      _ = 1 - μ.real {ω | ϑ ω ≤ ν} := by rw [hFeq]
  have hcdf : μ.real {ω | ϑ ω ≤ ν} = α := by
    have hlo := hν.1
    have hhi := hν.2
    rw [htail] at hhi
    linarith
  have htailα : μ.real {ω | ν ≤ ϑ ω} = 1 - α := by rw [htail, hcdf]
  refine ⟨hcdf, htailα, ?_⟩
  simpa only [htailα] using (eq_4_27 μ ϑ hϑ hint α hα0 hα1 ν hν).2
