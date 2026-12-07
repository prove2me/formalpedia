-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiMeas.reciprocal_clock_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T18:39:37.877738+00:00
-- url     : https://prove2.me/submissions/a7e0cc93-0e06-481a-9313-b08a3ea81aed

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The reciprocal-height function is continuous on all of ℝ, including at 0,
where nearby positive heights have exploding reciprocals and non-positive
heights are sent to ⊤. -/
private theorem positiveReciprocal_continuous :
    Continuous Clock.positiveReciprocal := by
  rw [continuous_iff_continuousAt]
  intro h
  rcases lt_trichotomy h 0 with hh | hh | hh
  · have hev : Clock.positiveReciprocal =ᶠ[𝓝 h] (fun _ => (⊤ : Mass)) := by
      filter_upwards [Iio_mem_nhds hh] with x hx
      simp [Clock.positiveReciprocal, not_lt.mpr (Set.mem_Iio.mp hx).le]
    exact continuousAt_const.congr hev.symm
  · subst hh
    have h0 : Clock.positiveReciprocal 0 = ⊤ := by
      simp [Clock.positiveReciprocal]
    have hlim : Tendsto Clock.positiveReciprocal (𝓝 0) (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nat]
      intro n
      have hδ : (0:ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with x hx
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      by_cases hx0 : 0 < x
      · have hx2 : x < ((n : ℝ) + 1)⁻¹ := lt_of_le_of_lt (le_abs_self x) hx
        have h1 : (n : ℝ) + 1 < x⁻¹ := by
          have h2 : (((n : ℝ) + 1)⁻¹)⁻¹ < x⁻¹ :=
            (inv_lt_inv₀ (by positivity : (0:ℝ) < ((n : ℝ) + 1)⁻¹) hx0).mpr hx2
          rwa [inv_inv] at h2
        have h3 : (n : Mass) < ENNReal.ofReal ((n : ℝ) + 1) := by
          have e1 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [e1, ENNReal.ofReal_natCast]
          exact_mod_cast Nat.lt_succ_self n
        simp only [Clock.positiveReciprocal, hx0, if_true]
        exact lt_of_lt_of_le h3 (ENNReal.ofReal_le_ofReal h1.le)
      · push Not at hx0
        rw [Clock.positiveReciprocal, if_neg (not_lt.mpr hx0)]
        exact lt_top_iff_ne_top.mpr (by simp)
    show Tendsto Clock.positiveReciprocal (𝓝 0) (𝓝 (Clock.positiveReciprocal 0))
    rwa [h0]
  · have hev : Clock.positiveReciprocal =ᶠ[𝓝 h] (fun x => ENNReal.ofReal x⁻¹) := by
      filter_upwards [Ioi_mem_nhds hh] with x hx
      simp [Clock.positiveReciprocal, Set.mem_Ioi.mp hx]
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_inv₀ hh.ne')).congr hev.symm

/-- The reciprocal Lamperti clock at a fixed time is measurable: the integrand
is jointly measurable as the pointwise limsup of dyadic right-endpoint
approximants, using right-continuity of the Lévy paths. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (t : Time) :
    Measurable (fun ω => Clock.reciprocal X.path ω t) := by
  classical
  let J := fun (n : ℕ) (t : Time) => Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time) / (2 : Time)^n
  let Q := fun (n : ℕ) (p : ℝ × Ω) =>
    Clock.positiveReciprocal (X.path (d n (J n p.1.toNNReal)) p.2)
  have hQ (n : ℕ) : Measurable (Q n) := by
    have hm : Measurable (fun p : ℝ × Ω => J n p.1.toNNReal) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp measurable_fst)).mul_const _)
    have hs : Measurable (fun p : ℕ × Ω =>
        Clock.positiveReciprocal (X.path (d n p.1) p.2)) := by
      apply measurable_from_prod_countable_right
      intro k
      show Measurable (fun ω => Clock.positiveReciprocal (X.path (d n k) ω))
      have hpm : Measurable Clock.positiveReciprocal :=
        positiveReciprocal_continuous.measurable
      have hcoord : Measurable (X.path (d n k)) := X.coordinate_measurable _
      exact hpm.comp hcoord
    exact hs.comp (hm.prodMk measurable_snd)
  let H := fun p : ℝ × Ω => limsup (fun n : ℕ => Q n p) atTop
  have hH : Measurable H := Measurable.limsup hQ
  have hpt : ∀ p : ℝ × Ω, H p =
      Clock.positiveReciprocal (X.path p.1.toNNReal p.2) := by
    intro p
    let s := p.1.toNNReal
    have ht : Tendsto (fun n : ℕ => d n (J n s)) atTop (nhdsWithin s (Ici s)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s,
        Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal s)⟩
    have hh0 : Tendsto (fun n : ℕ => X.path (d n (J n s)) p.2) atTop
        (nhds (X.path s p.2)) := (hX.1 p.2 s).comp ht
    have hc : ContinuousAt Clock.positiveReciprocal (X.path s p.2) :=
      positiveReciprocal_continuous.continuousAt
    have hh : Tendsto (fun n : ℕ => Q n p) atTop
        (nhds (Clock.positiveReciprocal (X.path s p.2))) :=
      hc.tendsto.comp hh0
    exact Tendsto.limsup_eq hh
  have hm : Measurable (fun ω => ∫⁻ s, H (s, ω) ∂(volume.restrict (Icc (0:ℝ) (t:ℝ)))) :=
    hH.lintegral_prod_left'
  have hfun : (fun ω => ∫⁻ s, H (s, ω) ∂(volume.restrict (Icc (0:ℝ) (t:ℝ)))) =
      (fun ω => Clock.reciprocal X.path ω t) := by
    funext ω
    unfold Clock.reciprocal
    apply lintegral_congr
    intro s
    exact hpt (s, ω)
  rwa [hfun] at hm
