-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.reflected_drawdown_given_clock_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:49:56.149435+00:00
-- url     : https://prove2.me/submissions/214f7756-1406-4c7b-8e21-1f4b9edd7eb0

import Theorems.hex_81.hex_32.Thm_Kyprianou_Ch10_Exercise102Repair_canonical_rational_clock_supremum_observer
import Theorems.hex_66.hex_22.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_infimum_equals_closed_supremum
import Theorems.hex_6e.hex_56.Thm_Kyprianou_Ch10_Exercise102Repair_open_closed_clock_supremum_product_ae
import Theorems.hex_dc.hex_09.Thm_Kyprianou_Ch10_Exercise102Repair_killing_clock_product_path_law
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_06.hex_e3.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_drawdown_infimum_marginal_law
import Theorems.hex_43.hex_90.Thm_AvramDividend_Classical_levy_exponential_real_clock_extrema_drawdown_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (runningSup)
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x q : Time) (hq : 0 < q)
    {F : Filtration Time m} (R : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hR : ∀ t w, R.X t w = X.path 0 w-X.path t w)
    (e : Ω → Mass) (he : AEMeasurable e (X.law (x : ℝ)))
    (hExp : Killing.HasExponentialKilling (X.law (x : ℝ)) e q)
    (hI : IndependentKilling X e) :
    ((X.law (x : ℝ)).prod (expMeasure (q : ℝ))).map
      (fun p : Ω × ℝ => ENNReal.ofReal
        (AvramDividend.Classical.runningSup R p.2.toNNReal p.1-R.X p.2.toNNReal p.1)) =
      (X.law (x : ℝ)).map (runningSup X x e) := by
  obtain ⟨G₀,hG₀,hG₁⟩ := Kyprianou.Ch10.Exercise102Repair.canonical_rational_clock_supremum_observer
  let rationalClockSupremum (a : ℝ) (p : (Time → ℝ) × Mass) := G₀ (a,p)
  have measurableRationalClockSupremumJoint : Measurable (fun p : ℝ × ((Time → ℝ) × Mass) =>
      rationalClockSupremum p.1 p.2) := hG₀
  have measurableRationalClockSupremum (a : ℝ) : Measurable (rationalClockSupremum a) :=
    hG₀.comp (measurable_const.prodMk measurable_id)
  have rationalClockSupremumEqOfRightContinuous (a : ℝ) (f : Time → ℝ) (e : Mass)
      (hf : ∀ t, ContinuousWithinAt f (Ici t) t) :
      rationalClockSupremum a (f,e) =
        sSup ((fun t : Time => (Real.toNNReal (f t-a) : Mass)) '' {t | (t : Mass) < e}) :=
    hG₁ a f e hf
  let P := X.law (x : ℝ)
  let E := expMeasure (q : ℝ)
  let Pq := P.prod E
  letI : IsProbabilityMeasure P := X.probability _
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure hqr
  let A (p : Ω × ℝ) := -sInf {y : ℝ | ∃ s : Time, s ≤ p.2.toNNReal ∧ y = R.X s p.1}
  let D (p : Ω × ℝ) := AvramDividend.Classical.runningSup R p.2.toNNReal p.1-R.X p.2.toNNReal p.1
  let G (t : Time) (w : Ω) : ℝ≥0∞ := Real.toNNReal (X.path t w-X.path 0 w)
  let O (p : Ω × ℝ) := sSup ((fun s : Time => G s p.1) '' Iio p.2.toNNReal)
  let C (p : Ω × ℝ) := sSup ((fun s : Time => G s p.1) '' Iic p.2.toNNReal)
  have hZ := AvramDividend.Classical.levy_exponential_real_clock_extrema_drawdown_measurable R
  have hD : Measurable D := hZ.snd
  have hA : Measurable A := hZ.fst.snd
  have hDm := AvramDividend.Classical.avram_ws01e_bt_new_original_clock_drawdown_infimum_marginal_law R (q : ℝ) hqr
  have hDm' : Pq.map D = Pq.map A := by simpa [D,A,R.X_zero] using hDm
  have hClosed : (fun p => ENNReal.ofReal (A p)) = C := by
    funext p
    have H := Kyprianou.Ch10.Exercise102Repair.reflected_infimum_equals_closed_supremum R X.path hR (X.path 0 p.1) p.2.toNNReal p.1 rfl
    simpa [A,C,G,R.X_zero] using H
  have hCm : Measurable C := hClosed ▸ (ENNReal.measurable_ofReal.comp hA)
  let Y : Ω → Time → ℝ := fun w t => X.path t w
  have hY : Measurable Y := measurable_pi_lambda _ X.coordinate_measurable
  let Z : Ω × ℝ → Mass := fun p => Real.toNNReal p.2
  have hZ' : Measurable Z := ENNReal.continuous_coe.measurable.comp
    (continuous_real_toNNReal.measurable.comp measurable_snd)
  have hOm : Measurable O := by
    have heq : O = fun p => rationalClockSupremum (X.path 0 p.1) (Y p.1,Z p) := by
      funext p
      rw [rationalClockSupremumEqOfRightContinuous _ _ _ (hX.1 p.1)]
      simp only [O,G,Y,Z,ENNReal.coe_lt_coe,Iio]
    rw [heq]
    exact measurableRationalClockSupremumJoint.comp
      (((X.coordinate_measurable 0).comp measurable_fst).prodMk ((hY.comp measurable_fst).prodMk hZ'))
  have hEq := Kyprianou.Ch10.Exercise102Repair.open_closed_clock_supremum_product_ae P (q : ℝ) hqr G hOm hCm
  have h0 : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable _ (measurableSet_singleton _))).mpr (X.initial _)
  have hOp : O =ᵐ[Pq] (fun p => rationalClockSupremum (x : ℝ) (Y p.1,Z p)) := by
    have H0 : ∀ᵐ p : Ω × ℝ ∂Pq, X.path 0 p.1 = (x : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae h0
    filter_upwards [H0] with p hp
    rw [rationalClockSupremumEqOfRightContinuous _ _ _ (hX.1 p.1)]
    simp only [O,G,Y,Z,hp,ENNReal.coe_lt_coe,Iio]
  have hE : runningSup X x e = fun w => rationalClockSupremum (x : ℝ) (Y w,e w) := by
    funext w
    rw [rationalClockSupremumEqOfRightContinuous _ _ _ (hX.1 w)]
    rfl
  have hh := congrArg (fun μ : Measure ((Time → ℝ) × Mass) =>
    μ.map (rationalClockSupremum (x : ℝ))) (Kyprianou.Ch10.Exercise102Repair.killing_clock_product_path_law X (x : ℝ) q hq e he hExp hI)
  have hyz : Measurable (fun p : Ω × ℝ => (Y p.1,Z p)) :=
    (hY.comp measurable_fst).prodMk hZ'
  change (P.map (fun w => (Y w,e w))).map (rationalClockSupremum (x : ℝ)) =
    (Pq.map (fun p => (Y p.1,Z p))).map (rationalClockSupremum (x : ℝ)) at hh
  rw [AEMeasurable.map_map_of_aemeasurable (measurableRationalClockSupremum _).aemeasurable
    (hY.aemeasurable.prodMk he), Measure.map_map (measurableRationalClockSupremum _) hyz] at hh
  change Pq.map (ENNReal.ofReal ∘ D) = P.map (runningSup X x e)
  calc
    _ = Pq.map C := by
      rw [← Measure.map_map ENNReal.measurable_ofReal hD,hDm',
        Measure.map_map ENNReal.measurable_ofReal hA]
      simpa only [Function.comp_def] using congrArg (fun F => Pq.map F) hClosed
    _ = Pq.map O := (Measure.map_congr hEq).symm
    _ = Pq.map (fun p => rationalClockSupremum (x : ℝ) (Y p.1,Z p)) := Measure.map_congr hOp
    _ = P.map (fun w => rationalClockSupremum (x : ℝ) (Y w,e w)) := hh.symm
    _ = _ := congrArg (fun F => P.map F) hE.symm
