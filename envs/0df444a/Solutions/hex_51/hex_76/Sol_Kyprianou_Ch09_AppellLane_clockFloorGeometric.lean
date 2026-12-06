-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.clockFloorGeometric
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:58.154017+00:00
-- url     : https://prove2.me/submissions/7c66cc86-7fb4-4d4b-8ebe-d3f1653a056e

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Exact strict survival probabilities already force the mass at infinity
to vanish, without requiring the clock itself to be measurable. -/
private theorem outerExpTopNull {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) :
    ν {u | e u = ⊤} = 0 := by
  apply eq_bot_iff.mpr
  have h : Tendsto (fun t : ℕ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
      atTop (𝓝 0) := by
    have hn : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlin := hn.const_mul_atTop_of_neg (neg_lt_zero.mpr hq)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp hlin)
  refine ge_of_tendsto h (Eventually.of_forall fun n => ?_)
  rw [← NNReal.coe_natCast, ← hexp]
  apply measure_mono
  intro u hu
  change e u = ⊤ at hu
  simp [hu]

/-- The weak and strict exponential tails agree even for an outer-law clock. -/
private theorem outerExpWeakTail {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (q : ℝ) (e : E → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) (t : ℝ≥0) :
    ν {u | (t : WithTop ℝ≥0) ≤ e u} = ENNReal.ofReal (Real.exp (-q * (t : ℝ))) := by
  refine le_antisymm ?_ ?_
  · by_cases ht : t = 0
    · simpa [ht] using measure_mono (μ := ν)
        (Set.subset_univ {u | (t : WithTop ℝ≥0) ≤ e u})
    · haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
      have hc : Continuous (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) := ENNReal.continuous_ofReal.comp (by fun_prop)
      refine ge_of_tendsto (hc.continuousAt.continuousWithinAt
        (s := Set.Iio t)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hexp]
      apply measure_mono
      intro u hu
      change (s : WithTop ℝ≥0) < e u
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs) hu
  · rw [← hexp]
    apply measure_mono
    intro u hu
    exact le_of_lt (show (t : WithTop ℝ≥0) < e u from hu)

/-- The integer part of a positive-rate independent exponential time has
geometric upper mass bounds and one additional unit window covers the time. -/
theorem solution {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) :
    let K := fun u : E => Nat.floor (((e u).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
    AEMeasurable K ν ∧
      (∀ m : ℕ, (ν.map K) {m} ≤ ENNReal.ofReal ((Real.exp (-q))^m)) ∧
      ∀ᵐ u ∂ν, e u ≤ (((K u + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) := by
  intro K
  have hK : AEMeasurable K ν := Nat.measurable_floor.comp_aemeasurable
    (NNReal.continuous_coe.measurable.comp_aemeasurable
      ((WithTop.measurable_untopD (0 : ℝ≥0)).comp_aemeasurable he))
  refine ⟨hK, ?_, ?_⟩
  · intro m
    rw [Measure.map_apply_of_aemeasurable hK (measurableSet_singleton m)]
    have hsub : K ⁻¹' {m} ⊆ {u | ((m : ℝ≥0) : WithTop ℝ≥0) ≤ e u} := by
      intro u hu
      change ((m : ℝ≥0) : WithTop ℝ≥0) ≤ e u
      rcases hU : e u with _ | t
      · exact le_top
      · have hm : Nat.floor (t : ℝ) = m := by
          change Nat.floor (((e u).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) = m at hu
          rw [hU] at hu
          change Nat.floor (t : ℝ) = m at hu
          exact hu
        have hmt : (m : ℝ) ≤ (t : ℝ) := by
          rw [← hm]
          exact Nat.floor_le t.2
        change ((m : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
        apply WithTop.coe_le_coe.mpr
        exact_mod_cast hmt
    calc
      _ ≤ ν {u | ((m : ℝ≥0) : WithTop ℝ≥0) ≤ e u} := measure_mono hsub
      _ = _ := by
        rw [outerExpWeakTail ν q e hexp (m : ℝ≥0), NNReal.coe_natCast,
          ← Real.exp_nat_mul, mul_comm]
  · have hfin : ∀ᵐ u ∂ν, e u ≠ ⊤ := by
      simpa only [ae_iff, not_not] using outerExpTopNull ν q hq e hexp
    filter_upwards [hfin] with u hu
    rcases hU : e u with _ | t
    · exact (hu hU).elim
    · change (t : WithTop ℝ≥0) ≤ (((K u + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
      apply WithTop.coe_le_coe.mpr
      have ht : (t : ℝ) ≤ ((K u + 1 : ℕ) : ℝ) := by
        change (t : ℝ) ≤ ((Nat.floor (((e u).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) + 1 : ℕ) : ℝ)
        rw [show e u = (t : WithTop ℝ≥0) from hU]
        change (t : ℝ) ≤ ((Nat.floor (t : ℝ) + 1 : ℕ) : ℝ)
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one (t:ℝ)).le
      exact_mod_cast ht
