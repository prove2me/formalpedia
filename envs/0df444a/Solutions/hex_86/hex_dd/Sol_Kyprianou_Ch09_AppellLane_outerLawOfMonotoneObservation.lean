-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.outerLawOfMonotoneObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:29:36.323817+00:00
-- url     : https://prove2.me/submissions/bf8fa2bf-a409-452a-9e6f-1f6c3e85091a

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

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

/-- The pullback of any increasing set of finite clock values is determined
by the strict survival probabilities, even if the clock is not measurable. -/
private theorem outerExpUpperSet {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (q : ℝ) (hq : 0 < q)
    (e : E → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (A : Set ℝ≥0) (hA : IsUpperSet A) (hAne : A.Nonempty) :
    ν {u | ∃ t ∈ A, e u = (t : WithTop ℝ≥0)} =
      ENNReal.ofReal (Real.exp (-q * ((sInf A : ℝ≥0) : ℝ))) := by
  let a : ℝ≥0 := sInf A
  have hbdd : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have htop := outerExpTopNull ν q hq e hexp
  refine le_antisymm ?_ ?_
  · rw [← outerExpWeakTail ν q e hexp a]
    apply measure_mono
    rintro u ⟨t, ht, hu⟩
    change (a : WithTop ℝ≥0) ≤ e u
    rw [hu]
    exact WithTop.coe_le_coe.mpr (csInf_le hbdd ht)
  · rw [← hexp a]
    calc
      ν {u | (a : WithTop ℝ≥0) < e u} ≤
          ν ({u | ∃ t ∈ A, e u = (t : WithTop ℝ≥0)} ∪ {u | e u = ⊤}) := by
        apply measure_mono
        intro u hu
        rcases h : e u with _ | t
        · exact Or.inr h
        · left
          have hu' : (a : WithTop ℝ≥0) < e u := hu
          rw [h] at hu'
          have ha : a < t := WithTop.coe_lt_coe.mp hu' 
          obtain ⟨s, hsA, hst⟩ := exists_lt_of_csInf_lt hAne ha
          exact ⟨t, hA hst.le hsA, h⟩
      _ ≤ _ := by
        simpa [htop] using (measure_union_le (μ := ν)
          {u | ∃ t ∈ A, e u = (t : WithTop ℝ≥0)} {u | e u = ⊤})

/- The underlying argument only compares upper sets of clock times. The
observable at infinity may take any value, since the clock is finite a.s. -/
theorem solution {Ω E E' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E']
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (ν' : Measure E') [IsProbabilityMeasure ν']
    (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0) (e' : E' → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (hexp' : ∀ t : ℝ≥0, ν' {u | (t : WithTop ℝ≥0) < e' u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (G : Ω → WithTop ℝ≥0 → ℝ)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => G w t))
    (hY : AEMeasurable (fun p : Ω × E => G p.1 (e p.2)) (P.prod ν))
    (hY' : AEMeasurable (fun p : Ω × E' => G p.1 (e' p.2)) (P.prod ν')) :
    (P.prod ν).map (fun p : Ω × E => G p.1 (e p.2)) =
    (P.prod ν').map (fun p : Ω × E' => G p.1 (e' p.2)) := by
  let Y : Ω × E → ℝ := fun p => G p.1 (e p.2)
  let Y' : Ω × E' → ℝ := fun p => G p.1 (e' p.2)
  have ht : ∀ᵐ u ∂ν, e u ≠ ⊤ := by
    rw [ae_iff]
    simpa using outerExpTopNull ν q hq e hexp
  have ht' : ∀ᵐ u ∂ν', e' u ≠ ⊤ := by
    rw [ae_iff]
    simpa using outerExpTopNull ν' q hq e' hexp'
  change (P.prod ν).map Y = (P.prod ν').map Y'
  rw [Measure.map_congr hY.ae_eq_mk, Measure.map_congr hY'.ae_eq_mk]
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply hY.measurable_mk measurableSet_Ici,
      Measure.map_apply hY'.measurable_mk measurableSet_Ici,
      Measure.prod_apply (hY.measurable_mk measurableSet_Ici),
      Measure.prod_apply (hY'.measurable_mk measurableSet_Ici)]
  apply lintegral_congr_ae
  filter_upwards [hmono, Measure.ae_ae_of_ae_prod hY.ae_eq_mk,
    Measure.ae_ae_of_ae_prod hY'.ae_eq_mk] with w hw hω hω'
  let A : Set ℝ≥0 := {t | a ≤ G w t}
  have hm : IsUpperSet A := fun _ _ hst hs => le_trans hs (hw hst)
  have hfirst : ν (Prod.mk w ⁻¹' (hY.mk Y ⁻¹' Set.Ici a)) =
      ν {u | ∃ t ∈ A, e u = (t : WithTop ℝ≥0)} := by
    apply measure_congr
    filter_upwards [hω, ht] with u hu htu
    change (a ≤ hY.mk Y (w, u)) = (∃ t ∈ A, e u = (t : WithTop ℝ≥0))
    change G w (e u) = _ at hu
    rw [← hu]
    rcases h : e u with _ | t
    · exact (htu h).elim
    · apply propext
      change (a ≤ G w (t : WithTop ℝ≥0)) ↔
        ∃ v ∈ A, (t : WithTop ℝ≥0) = (v : WithTop ℝ≥0)
      constructor
      · exact fun h => ⟨t, h, rfl⟩
      · rintro ⟨v, hv, he⟩
        exact WithTop.coe_injective he ▸ (show a ≤ G w (v : WithTop ℝ≥0) from hv)
  have hsecond : ν' (Prod.mk w ⁻¹' (hY'.mk Y' ⁻¹' Set.Ici a)) =
      ν' {u | ∃ t ∈ A, e' u = (t : WithTop ℝ≥0)} := by
    apply measure_congr
    filter_upwards [hω', ht'] with u hu htu
    change (a ≤ hY'.mk Y' (w, u)) = (∃ t ∈ A, e' u = (t : WithTop ℝ≥0))
    change G w (e' u) = _ at hu
    rw [← hu]
    rcases h : e' u with _ | t
    · exact (htu h).elim
    · apply propext
      change (a ≤ G w (t : WithTop ℝ≥0)) ↔
        ∃ v ∈ A, (t : WithTop ℝ≥0) = (v : WithTop ℝ≥0)
      constructor
      · exact fun h => ⟨t, h, rfl⟩
      · rintro ⟨v, hv, he⟩
        exact WithTop.coe_injective he ▸ (show a ≤ G w (v : WithTop ℝ≥0) from hv)
  rw [hfirst, hsecond]
  by_cases hA : A.Nonempty
  · rw [outerExpUpperSet ν q hq e hexp A hm hA, outerExpUpperSet ν' q hq e' hexp' A hm hA]
  · have hA0 := Set.not_nonempty_iff_eq_empty.mp hA
    simp [hA0]
