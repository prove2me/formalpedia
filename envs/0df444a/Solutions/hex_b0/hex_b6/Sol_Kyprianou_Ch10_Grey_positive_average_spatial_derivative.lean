-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_average_spatial_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:16:53.70259+00:00
-- url     : https://prove2.me/submissions/2b8946d6-afbf-4fe9-8ef6-255811ac0909

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (F D : ℝ → ℝ → ℝ)
    (hF : ∀ q > 0, Continuous (F q))
    (hD : ∀ q > 0, ∀ s, HasDerivAt (fun z => F z s) (D q s) q)
    (hpos : ∀ q > 0, ∀ s ∈ Icc (0:ℝ) 1, 0 < D q s)
    (hbound : ∀ a > 0, ∃ C : ℝ, ∀ q ∈ Ioo (a/2) (3*a/2),
      ∀ s ∈ Icc (0:ℝ) 1, ‖D q s‖ ≤ C)
    (a : ℝ) (ha : 0 < a) :
    ∃ d > 0, HasDerivAt (fun q => ∫ s in (0:ℝ)..1, F q s) d a := by
  obtain ⟨C,hC⟩ := hbound a ha
  let e (n : ℕ) : ℝ := 1 / (n+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have het : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall he⟩
  have hmeas : Measurable (D a) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n s => (e n)⁻¹ * (F (a + e n) s - F a s))
    · intro n
      exact (((hF _ (add_pos ha (he n))).measurable.sub (hF a ha).measurable).const_mul _)
    · exact tendsto_pi_nhds.2 fun s => by
        simpa only [smul_eq_mul, Function.comp_def] using ((hD a ha s).tendsto_slope_zero_right.comp het)
  have hsub : Ioo (a/2) (3*a/2) ⊆ Ioi (0 : ℝ) := fun _ h =>
    (by positivity : 0 < a/2).trans h.1
  have hfI : ∀ᶠ q in 𝓝 a, AEStronglyMeasurable (F q) (volume.restrict (uIoc (0:ℝ) 1)) := by
    filter_upwards [Ioi_mem_nhds ha] with q hq
    exact (hF q hq).aestronglyMeasurable
  have hU : uIoc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  obtain ⟨hI,hJ⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := D) (μ := volume) (a := (0 : ℝ)) (b := 1)
    (Ioo_mem_nhds (by linarith : a/2 < a) (by linarith : a < 3*a/2))
    hfI ((hF a ha).intervalIntegrable 0 1) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun s hs q hq => hC q hq s (hU hs))
    intervalIntegrable_const (Eventually.of_forall fun s _ q hq => hD q (hsub hq) s)
  exact ⟨_, intervalIntegral.intervalIntegral_pos_of_pos_on hI
    (fun s hs => hpos a ha s (Ioo_subset_Icc_self hs)) zero_lt_one, hJ⟩
