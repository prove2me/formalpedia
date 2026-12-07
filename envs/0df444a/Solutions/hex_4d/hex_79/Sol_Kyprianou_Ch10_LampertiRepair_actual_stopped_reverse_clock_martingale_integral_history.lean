-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_stopped_reverse_clock_martingale_integral_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:22:44.992531+00:00
-- url     : https://prove2.me/submissions/324b25e9-7b84-4242-83a3-449fd0e94082

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_ba.hex_b7.Thm_Kyprianou_Ch10_LampertiRepair_minimum_of_bounded_extended_stops_is_finite_stopping_time
import Theorems.hex_c8.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_bounded_martingale_optional_sampling_on_actual_stopped_history
import Theorems.hex_ef.hex_5d.Thm_Kyprianou_Ch10_LampertiRepair_true_stopped_reverse_clock_recovers_truncated_operational_time
import Theorems.hex_05.hex_0a.Thm_Kyprianou_Ch10_LampertiRepair_signed_population_compensator_as_true_stopped_reverse_clock

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (F : Filtration Time m) (M E : Time → Ω → ℝ)
    (hM : Martingale M F (Y.law x))
    (hr : ∀ᵐ w ∂Y.law x, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (f : Ω → ℝ → ℝ) (hf : ∀ w, Measurable (f w))
    (hRep : ∀ᵐ w ∂Y.law x, ∀ t,
      M t w = E t w - ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y.process r.toNNReal w).toReal * f w r)
    (b : Ω → Mass) (hb : IsStoppingTime F b) (T : Time) (hT : ∀ w, b w ≤ (T : Mass))
    (B : Ω → ℝ) (hB : Integrable B (Y.law x))
    (hDom : ∀ᵐ w ∂Y.law x, ∀ t ≤ T+1, ‖M t w‖ ≤ B w)
    (θ : Mass → Ω → Mass) (hθ : ∀ u, IsStoppingTime F (θ u))
    (hθm : ∀ w, Monotone (fun u => θ u w))
    (hθEq : ∀ᵐ w ∂Y.law x, ∀ u, θ u w = Clock.inverse (Clock.occupation Y.process w) u)
    (c : Ω → ℝ → ℝ≥0) (hc : ∀ w, Measurable (c w))
    (hi : ∀ w a z, IntervalIntegrable (fun r => (c w r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ w r, δ ≤ (c w r : ℝ))
    (hAgree : ∀ᵐ w ∂Y.law x, ∀ r ∈ Ioo (0 : ℝ) (b w).toReal, Y.process r.toNNReal w = c w r)
    (u v : Time) (huv : u ≤ v) :
    ∃ (ρ : Time → Ω → Time)
      (hρ : ∀ q, IsStoppingTime F (fun w => (ρ q w : WithTop Time))),
      (∀ w q, ρ q w = (min (θ (q : Mass) w) (b w)).toNNReal) ∧
      ∀ (A : Set Ω), MeasurableSet[(hρ u).measurableSpace] A →
      (∫ w in A,
        (E (ρ u w) w -
          ∫ s in Ioc 0 (min (u : Mass) (Clock.occupation Y.process w (b w).toNNReal)).toReal,
            f w ((min (Clock.inverse (Clock.occupation Y.process w) (ENNReal.ofReal s)) (b w)).toReal))
        ∂Y.law x) =
      ∫ w in A,
        (E (ρ v w) w -
          ∫ s in Ioc 0 (min (v : Mass) (Clock.occupation Y.process w (b w).toNNReal)).toReal,
            f w ((min (Clock.inverse (Clock.occupation Y.process w) (ENNReal.ofReal s)) (b w)).toReal))
        ∂Y.law x := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  let ρ (q : Time) (w : Ω) := (min (θ (q : Mass) w) (b w)).toNNReal
  have hρ (q : Time) : IsStoppingTime F (fun w => (ρ q w : WithTop Time)) :=
    Kyprianou.Ch10.LampertiRepair.minimum_of_bounded_extended_stops_is_finite_stopping_time F (θ (q : Mass)) b (hθ _) hb T hT
  have bFinite (w : Ω) : b w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hT w)
  have hρb (q : Time) (w : Ω) : ρ q w ≤ (b w).toNNReal :=
    ENNReal.toNNReal_mono (bFinite w) (min_le_right _ _)
  have hρT (q : Time) (w : Ω) : ρ q w ≤ T := (hρb q w).trans (by
    simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top (hT w))
  have hρm (w : Ω) : ρ u w ≤ ρ v w := ENNReal.toNNReal_mono
    (ne_top_of_le_ne_top (bFinite w) (min_le_right _ _))
    (min_le_min_right _ (hθm w (ENNReal.coe_le_coe.mpr huv)))
  refine ⟨ρ,hρ,fun _ _ => rfl,?_⟩
  intro A hA
  have hOpt := Kyprianou.Ch10.LampertiRepair.bounded_martingale_optional_sampling_on_actual_stopped_history
    (Y.law x) F M hM hr (ρ u) (ρ v) (hρ u) (hρ v) hρm T (hρT v) B hB hDom A hA
  have hPath (q : Time) : ∀ᵐ w ∂(Y.law x).restrict A,
      M (ρ q w) w = E (ρ q w) w -
        ∫ s in Ioc 0 (min (q : Mass) (Clock.occupation Y.process w (b w).toNNReal)).toReal,
          f w ((min (Clock.inverse (Clock.occupation Y.process w) (ENNReal.ofReal s)) (b w)).toReal) := by
    filter_upwards [ae_restrict_of_ae hRep,ae_restrict_of_ae hθEq,ae_restrict_of_ae hAgree] with w hmw hθw hcw
    let d := (b w).toNNReal
    have hd : (d : Mass) = b w := ENNReal.coe_toNNReal (bFinite w)
    have hcw' : ∀ r ∈ Ioo (0 : ℝ) (d : ℝ), Y.process r.toNNReal w = c w r := hcw
    have hb' : ρ q w ≤ d := hρb q w
    have hC : Clock.occupation Y.process w (ρ q w) = min (q : Mass) (Clock.occupation Y.process w d) := by
      change Clock.occupation Y.process w ((min (θ (q : Mass) w) (b w)).toNNReal) = _
      rw [hθw,← hd]
      exact Kyprianou.Ch10.LampertiRepair.true_stopped_reverse_clock_recovers_truncated_operational_time Y.process w (c w) d (hc w)
        (hi w) δ hδ (hpos w) hcw' q
    have hSub := Kyprianou.Ch10.LampertiRepair.signed_population_compensator_as_true_stopped_reverse_clock
      Y.process w (c w) d (hc w) (hi w) δ hδ (hpos w) hcw'
      (f w) (hf w) (ρ q w) hb'
    rw [hmw, hSub, hC, hd]
  exact ((integral_congr_ae (hPath u)).symm.trans hOpt).trans (integral_congr_ae (hPath v))
