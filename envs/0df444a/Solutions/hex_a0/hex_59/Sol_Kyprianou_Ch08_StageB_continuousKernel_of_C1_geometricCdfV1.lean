-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.continuousKernel_of_C1_geometricCdfV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:46.819942+00:00
-- url     : https://prove2.me/submissions/e482b91c-1f01-4ffa-8e3f-3ccef04b8360

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_f5.hex_a6.Thm_Kyprianou_Ch08_StageB_geometricScaleRenewalStepV1
import Theorems.hex_2c.hex_86.Thm_Kyprianou_Ch08_StageB_positiveScaleMeasureDensityOfContDiffOneV1
import Theorems.hex_7f.hex_df.Thm_Kyprianou_Ch08_StageB_kernelContinuousOfRenewalDensityEquationV1
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (κ U : ℝ → ℝ) (G : Measure ℝ) [IsFiniteMeasure G]
    (hκm : Measurable κ) (hκI : Integrable κ volume)
    (hκz : ∀ x ≤ 0, κ x = 0) (hκp : ∀ x, 0 ≤ κ x)
    (hκA : AntitoneOn κ (Ioi (0 : ℝ)))
    (hU0 : ContinuousOn U (Ici (0 : ℝ)))
    (hUm : MonotoneOn U (Ici (0 : ℝ))) (hU : IsScaleMeasure U G)
    (M : ℕ → Measure ℝ) (hG : G = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (hUC : ContDiffOn ℝ 1 U (Ioi (0 : ℝ))) :
    ContinuousOn κ (Ioi (0 : ℝ)) := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (κ x))
  have : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hκI (Eventually.of_forall hκp)]
    exact ENNReal.ofReal_lt_top⟩
  have hMSF : ∀ n, SFinite (M n) := by
    intro n
    induction n with
    | zero =>
      rw [hM0]
      infer_instance
    | succ n ih =>
      have : SFinite (M n) := ih
      rw [hMrec]
      change SFinite (ν.conv (M n))
      infer_instance
  have hν0 : ν (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with x hx
    rw [hκz x hx, ENNReal.ofReal_zero, Pi.zero_apply]
  have hStep := geometricScaleRenewalStepV1 ν G M hM0 hMrec hG hν0 hU.1 (1 : ℝ≥0∞)
  have hGres : G.restrict (Ioi (0 : ℝ)) = ν.conv G := by simpa only [one_smul] using hStep.1
  have hGdecomp : G = Measure.dirac (0 : ℝ) + G.restrict (Ioi (0 : ℝ)) := by
    simpa only [one_smul] using hStep.2
  let f := (Ioi (0 : ℝ)).indicator (deriv U)
  obtain ⟨hfp, hfI, hfden⟩ := positiveScaleMeasureDensityOfContDiffOneV1
    U G hU0 hUm hUC hU.2.2
  change G.restrict (Ioi (0 : ℝ)) = volume.withDensity (fun x => ENNReal.ofReal (f x)) at hfden
  have hfm : Measurable f := (measurable_deriv U).indicator measurableSet_Ioi
  have hfz (x : ℝ) (hx : x ≤ 0) : f x = 0 := indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _
  have hfc : ContinuousOn f (Ioi (0 : ℝ)) :=
    (hUC.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).congr (fun _ hx => indicator_of_mem hx _)
  apply kernelContinuousOfRenewalDensityEquationV1 κ f 1 zero_lt_one hκm hfm hκI hfI
    hκz hfz hκp hfp hκA hfc
  change (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
    ENNReal.ofReal 1 • ν + ν.conv (volume.withDensity (fun x => ENNReal.ofReal (f x)))
  calc
    _ = G.restrict (Ioi (0 : ℝ)) := hfden.symm
    _ = ν.conv G := hGres
    _ = ν.conv (Measure.dirac (0 : ℝ) + G.restrict (Ioi (0 : ℝ))) :=
      congrArg (fun μ : Measure ℝ => ν.conv μ) hGdecomp
    _ = _ := by rw [Measure.conv_add, Measure.conv_dirac_zero, hfden, ENNReal.ofReal_one, one_smul]
