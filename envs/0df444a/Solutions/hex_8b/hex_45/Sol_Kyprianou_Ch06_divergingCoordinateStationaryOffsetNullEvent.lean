-- Prove2me | solution 1 for Kyprianou.Ch06.divergingCoordinateStationaryOffsetNullEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:00:30.843138+00:00
-- url     : https://prove2.me/submissions/7c30b1d8-736d-4bec-9ed3-98858a208976

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.IdentDistrib
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Divergence of the first coordinate and tightness of the second exclude persistent nonpositive sums. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : ℕ → Omega → ℝ)
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (hAtop : ∀ᵐ w ∂P, Tendsto (fun n => A n w) atTop atTop)
    (hLaw : ∀ n, IdentDistrib (B n) (B 0) P P)
    (E : Set Omega)
    (hE : ∀ n, ∀ᵐ w ∂P, w ∈ E → A n w + B n w ≤ 0) :
    P E = 0 := by
  let U (k n : ℕ) : Set Omega := {w | A n w ≤ (k:ℝ)}
  let V (k : ℕ) : Set Omega := {w | B 0 w ≤ -(k:ℝ)}
  have hU (k : ℕ) : Tendsto (fun n => P (U k n)) atTop (nhds 0) := by
    simpa only [measure_empty] using
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ:=P)
        (As:=U k) atTop (show MeasurableSet (∅ : Set Omega) by simp)
        (fun n => measurableSet_le (hA n) measurable_const) (by
          filter_upwards [hAtop] with w hw
          filter_upwards [tendsto_atTop.mp hw ((k:ℝ)+1)] with n hn
          change (A n w ≤ (k:ℝ)) ↔ False
          constructor
          · intro h; linarith
          · exact False.elim))
  have hV : Tendsto (fun k => P (V k)) atTop (nhds 0) := by
    simpa only [measure_empty] using
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ:=P)
        (As:=V) atTop (show MeasurableSet (∅ : Set Omega) by simp)
        (fun n => measurableSet_le (hB 0) measurable_const) (by
          filter_upwards with w
          obtain ⟨n,hn⟩ := exists_nat_gt (-B 0 w)
          filter_upwards [eventually_ge_atTop n] with k hk
          have hkr : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
          change (B 0 w ≤ -(k:ℝ)) ↔ False
          constructor
          · intro h; linarith
          · exact False.elim))
  have hbd (k n : ℕ) : P E ≤ P (U k n) + P (V k) := by
    let W : Set Omega := {w | B n w ≤ -(k:ℝ)}
    have hEq : P W = P (V k) := (hLaw n).measure_mem_eq measurableSet_Iic
    have hsub : E ≤ᵐ[P] (U k n ∪ W : Set Omega) := by
      filter_upwards [hE n] with w hw
      intro he
      have hs := hw he
      change A n w ≤ (k:ℝ) ∨ B n w ≤ -(k:ℝ)
      by_contra! h
      linarith [h.1,h.2]
    calc
      P E ≤ P (U k n ∪ W) := measure_mono_ae hsub
      _ ≤ P (U k n) + P W := measure_union_le _ _
      _ = P (U k n) + P (V k) := by rw [hEq]
  have hsmall (k : ℕ) : P E ≤ P (V k) := by
    have hl : Tendsto (fun n => P (U k n) + P (V k)) atTop (nhds (P (V k))) := by
      simpa using (hU k).add (tendsto_const_nhds : Tendsto (fun _ : ℕ => P (V k)) atTop (nhds (P (V k))))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl (hbd k)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hV hsmall) bot_le
