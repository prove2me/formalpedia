-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.continuousPotentialDensityWindows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:32:50.787314+00:00
-- url     : https://prove2.me/submissions/d8897aab-fe55-46a0-a2d6-5803e6d40ea4

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Integrate the continuous potential density over a positive interval, and rewrite its mass as the difference of the two strict potential tails. The creeping density identity scales the integral by drift. -/
theorem solution
    (V : Measure ℝ) [IsFiniteMeasure V] (p u : ℝ → ℝ) (d : ℝ)
    (hc : ContinuousOn u (Ioi 0))
    (hn : ∀ x, 0 < x → 0 ≤ u x)
    (hD : V.restrict (Ioi 0) =
      ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (u x)))
    (hp : ∀ x, 0 < x → p x = d*u x) :
    ∀ x y : ℝ, 0 < x → x < y → IntegrableOn p (Ioo x y) ∧
      (∫ t in Ioo x y, p t) = d*((V (Ioi x)).toReal-(V (Ioi y)).toReal) := by
  intro x y hx hxy
  have hsub : Icc x y ⊆ Ioi 0 := fun z hz => hx.trans_le hz.1
  have hu : IntegrableOn u (Ioc x y) := (hc.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioc x y), 0 ≤ u z := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with z hz
    exact hn z (hx.trans hz.1)
  have hsets : Ioc x y ∩ Ioi (0 : ℝ) = Ioc x y :=
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans hsub)
  have hv : V (Ioc x y) = ∫⁻ z in Ioc x y, ENNReal.ofReal (u z) := by
    have he := congrArg (fun M : Measure ℝ => M (Ioc x y)) hD
    rw [Measure.restrict_apply measurableSet_Ioc,hsets,
      withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans hsub)] at he
    exact he
  have hr : (V (Ioc x y)).toReal = ∫ z in Ioc x y, u z := by
    rw [hv, ← ofReal_integral_eq_lintegral_ofReal hu hpos,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]
  have hdiff : V (Ioc x y) = V (Ioi x) - V (Ioi y) := by
    rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hxy.le)
      measurableSet_Ioi.nullMeasurableSet (measure_ne_top V _)]
  have hreal : (V (Ioc x y)).toReal = (V (Ioi x)).toReal-(V (Ioi y)).toReal := by
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono (Ioi_subset_Ioi hxy.le)) (measure_ne_top V _)]
  have hEq : Set.EqOn p (fun t => d*u t) (Ioo x y) := fun t ht => hp t (hx.trans ht.1)
  have hi : IntegrableOn p (Ioo x y) := by
    apply ((hu.mono_set Ioo_subset_Ioc_self).const_mul d).congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with z hz
    exact (hEq hz).symm
  refine ⟨hi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hEq, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← hr,hreal]
