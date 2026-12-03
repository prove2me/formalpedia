-- Prove2me | solution 1 for Kyprianou.Ch05.karamataMonoDensityAbelian
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:54.41686+00:00
-- url     : https://prove2.me/submissions/bcda3819-e43c-4e23-aaad-ef6ecaa91909

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

set_option autoImplicit false

noncomputable section

namespace KaramataLocalFinitenessCounterexample

def density (x : ℝ) : ℝ := if x < 1 then x⁻¹ else 1

def potential : Measure ℝ :=
  (volume.restrict (Set.Ici 0)).withDensity (fun x => ENNReal.ofReal (density x))

lemma inverse_integral_infinite :
    (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x⁻¹)) = ⊤ := by
  by_contra hfinite
  have hnonneg : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioo 0 1), 0 ≤ x⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact inv_nonneg.mpr hx.1.le
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 1) :=
    (lintegral_ofReal_ne_top_iff_integrable
      measurable_inv.aestronglyMeasurable hnonneg).mp hfinite
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    simpa only [Real.rpow_neg_one] using hint
  have himpossible : (-1 : ℝ) < -1 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow
  exact lt_irrefl _ himpossible

lemma potential_unit_interval : potential (Set.Ioo 0 1) = ⊤ := by
  rw [potential, withDensity_apply _ measurableSet_Ioo]
  rw [Measure.restrict_restrict_of_subset
    (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ici 0 from fun _ hx => hx.1.le)]
  rw [lintegral_congr_ae
    (show (fun x : ℝ => ENNReal.ofReal (density x)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (fun x : ℝ => ENNReal.ofReal (x⁻¹)) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp [density, hx.2])]
  exact inverse_integral_infinite

lemma potential_interval_top (x : ℝ) (hx : 1 ≤ x) :
    potential (Set.Icc 0 x) = ⊤ := by
  apply top_unique
  rw [← potential_unit_interval]
  exact measure_mono (fun y hy => ⟨hy.1.le, hy.2.le.trans hx⟩)

lemma density_nonnegative (x : ℝ) (hx : 0 ≤ x) : 0 ≤ density x := by
  by_cases h : x < 1
  · simpa [density, h] using inv_nonneg.mpr hx
  · simp [density, h]

lemma density_ultimately_monotone : Kyprianou.Ch05.UltimatelyMonotone density := by
  refine ⟨1, Or.inl ?_⟩
  intro a ha b hb hab
  change (1 : ℝ) ≤ a at ha
  change (1 : ℝ) ≤ b at hb
  simp [density, not_lt.mpr ha, not_lt.mpr hb]

lemma constant_slowly_varying :
    Kyprianou.Ch05.SlowlyVaryingAtInfinity (fun _ : ℝ => 1) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact zero_lt_one
  · intro c hc
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))

lemma density_ratio_limit :
    Tendsto (fun x : ℝ => density x / (x ^ ((1 : ℝ) - 1) * 1 / Real.Gamma 1))
      atTop (𝓝 1) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp [density, not_lt.mpr hx]

lemma cumulative_ratio_limit_zero :
    Tendsto (fun x : ℝ =>
      (Kyprianou.Ch05.cumulativePotential potential x).toReal /
        (x ^ (1 : ℝ) * 1 / Real.Gamma (1 + 1))) atTop (𝓝 0) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp [Kyprianou.Ch05.cumulativePotential, potential_interval_top x hx]

end KaramataLocalFinitenessCounterexample

open Kyprianou.Ch05 KaramataLocalFinitenessCounterexample

theorem solution : ¬ (∀ (U : Measure Real) (u L : Real → Real) (rho : Real)
    (_hL : SlowlyVaryingAtInfinity L)
    (_hRho : 0 < rho)
    (_hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (_hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (_hEventuallyMonotone : UltimatelyMonotone u),
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1)) →
    (Tendsto
       (fun x : Real =>
         (cumulativePotential U x).toReal /
           (x ^ rho * L x / Real.Gamma (1 + rho)))
       atTop (nhds 1))) := by
  intro h
  have hbad := h potential density (fun _ => 1) 1 constant_slowly_varying
    zero_lt_one rfl density_nonnegative density_ultimately_monotone density_ratio_limit
  exact zero_ne_one (tendsto_nhds_unique cumulative_ratio_limit_zero hbad)
