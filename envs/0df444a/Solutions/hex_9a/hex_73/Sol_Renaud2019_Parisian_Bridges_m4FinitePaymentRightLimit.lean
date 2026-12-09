-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FinitePaymentRightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:39.277919+00:00
-- url     : https://prove2.me/submissions/65535dc5-5e5b-4edf-a487-22a4e7fb76f4

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A finite family of funded-payment instants yields a left-continuous
cumulative control. Its right limit includes exactly the payment at the
present instant, also at time zero. -/
theorem solution (n : ℕ) (T : Fin n → ℝ≥0∞) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let F (t : ℝ≥0) := ∑ i, if T i < (t:ℝ≥0∞) then d i else 0
    F 0 = 0 ∧ Monotone F ∧ (∀ t, ContinuousWithinAt F (Iic t) t) ∧
    ∀ t, rightLimit (fun u (_ : Unit) => F u) t () =
      ∑ i, if T i ≤ (t:ℝ≥0∞) then d i else 0 := by
  dsimp only
  let F (t : ℝ≥0) := ∑ i, if T i < (t:ℝ≥0∞) then d i else 0
  let G (t : ℝ≥0) := ∑ i, if T i ≤ (t:ℝ≥0∞) then d i else 0
  have hMon : Monotone F := by
    intro t u htu
    apply Finset.sum_le_sum
    intro i _
    by_cases h : T i < (t:ℝ≥0∞)
    · simp [h,h.trans_le (ENNReal.coe_le_coe.mpr htu)]
    · by_cases h' : T i < (u:ℝ≥0∞) <;> simp [h,h',hd i]
  refine ⟨by simp [F,not_lt_zero],hMon,?_,?_⟩
  · intro t
    have H (i : Fin n) : ∀ᶠ u : ℝ≥0 in 𝓝[Iic t] t,
        (if T i < (u:ℝ≥0∞) then d i else 0) = (if T i < (t:ℝ≥0∞) then d i else 0) := by
      by_cases h : T i < (t:ℝ≥0∞)
      · have ht : ∀ᶠ u : ℝ≥0 in 𝓝 t, T i < (u:ℝ≥0∞) :=
          ENNReal.continuous_coe.continuousAt.tendsto.eventually (Ioi_mem_nhds h)
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with u hu
        simp [hu,h]
      · filter_upwards [self_mem_nhdsWithin (s := Iic t) (a := t)] with u hu
        have he : ¬T i < (u:ℝ≥0∞) := fun hu' => h (hu'.trans_le (ENNReal.coe_le_coe.mpr hu))
        simp [h,he]
    have he : F =ᶠ[𝓝[Iic t] t] fun _ => F t := by
      have hh := (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).mpr (fun i _ => H i)
      filter_upwards [hh] with u hu
      exact Finset.sum_congr rfl hu
    exact tendsto_const_nhds.congr' he.symm
  · intro t
    have H (i : Fin n) : ∀ᶠ u : ℝ≥0 in 𝓝[>] t,
        (if T i < (u:ℝ≥0∞) then d i else 0) = (if T i ≤ (t:ℝ≥0∞) then d i else 0) := by
      by_cases h : T i ≤ (t:ℝ≥0∞)
      · filter_upwards [self_mem_nhdsWithin (s := Ioi t) (a := t)] with u hu
        have he : T i < (u:ℝ≥0∞) := h.trans_lt (ENNReal.coe_lt_coe.mpr hu)
        simp [h,he]
      · have ht : ∀ᶠ u : ℝ≥0 in 𝓝 t, (u:ℝ≥0∞) < T i :=
          ENNReal.continuous_coe.continuousAt.tendsto.eventually (Iio_mem_nhds (lt_of_not_ge h))
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with u hu
        simp [h,hu.not_gt]
    have hh := (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).mpr (fun i _ => H i)
    have hG : ∀ᶠ u : ℝ≥0 in 𝓝[>] t, F u = G t := by
      filter_upwards [hh] with u hu
      exact Finset.sum_congr rfl hu
    have hGT : ∀ᶠ u : ℝ≥0 in 𝓝[>] t, t < u := self_mem_nhdsWithin
    have hNe : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t+1,by simp⟩
    obtain ⟨s,hs,hse⟩ := (hGT.and hG).exists
    change (⨅ u : Ioi t, F u) = G t
    have hlow (u : Ioi t) : G t ≤ F u := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : T i ≤ (t:ℝ≥0∞)
      · simp [h,h.trans_lt (ENNReal.coe_lt_coe.mpr u.2)]
      · by_cases h' : T i < ((u:ℝ≥0):ℝ≥0∞) <;> simp [h,h',hd i]
    exact le_antisymm ((ciInf_le ⟨G t,fun z ⟨u,hu⟩ => hu ▸ hlow u⟩ ⟨s,hs⟩).trans_eq hse)
      (le_ciInf hlow)
