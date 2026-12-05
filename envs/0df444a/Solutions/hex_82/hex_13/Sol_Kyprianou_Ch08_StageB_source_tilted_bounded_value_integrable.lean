-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_tilted_bounded_value_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:50.390627+00:00
-- url     : https://prove2.me/submissions/645fa8b6-1d2a-4276-8828-97fd2c9017ac

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5a.hex_b7.Thm_Kyprianou_Ch08_StageB_source_real_tilt_density_martingale
import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q θ r : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (n : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hρ : MeasureTheory.IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0))) (hb : ∀ w, ρ w ≤ n) :
    Integrable (fun w => Real.exp (-q*(ρ w : ℝ) + θ*(r+D.X (ρ w) w))) P := by
  let Z := fun (s : ℝ≥0) w => Real.exp (θ * D.X s w - ψ θ * (s : ℝ))
  let c := fun w => Real.exp (θ*r + (ψ θ - q)*(ρ w : ℝ))
  let C := Real.exp (θ*r + |ψ θ - q| * (n : ℝ))
  obtain ⟨hM, hR, _⟩ := source_real_tilt_density_martingale Ω P D F hF ψ hψ θ hθ
  have hj : Integrable (fun w => Z (ρ w) w) P := by
    simpa only [Set.indicator_univ] using
      (Kyprianou.Ch03.boundedStoppingDensityEventV1 P F Z hM hR ρ hρ n hb univ
        MeasurableSet.univ).1
  have hρM : Measurable (fun w => (ρ w : ℝ)) := by
    have hm : Measurable (fun w => (ρ w : WithTop ℝ≥0)) :=
      hρ.measurable.mono hρ.measurableSpace_le le_rfl
    simpa only [WithTop.untopD_coe, Function.comp_def] using
      measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD 0).comp hm)
  have hc : Measurable c := Real.measurable_exp.comp
    (measurable_const.add (measurable_const.mul hρM))
  have hProd : Integrable (fun w => c w * Z (ρ w) w) P := by
    refine (hj.norm.const_mul C).mono' (hc.aestronglyMeasurable.mul hj.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.norm_eq_abs, abs_mul, show |c w| = c w from abs_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (le_abs_self _) (ρ w).coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hb w)) (abs_nonneg _))) _
  apply hProd.congr
  filter_upwards [] with w
  dsimp [c,Z]
  rw [← Real.exp_add]
  congr 1
  ring
