-- Prove2me | solution 1 for Noba2018.Periodic.closed_arrival_sum_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:16:31.713602+00:00
-- url     : https://prove2.me/submissions/c3609f2c-c98c-48f4-9923-0469bf6638f7

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem closed_arrival_sum_eq_horizon_gate
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (θ H : ℝ≥0) (hθ : θ ≤ H) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.range (count T θ ω), F i) =
      ∑ i ∈ Finset.range (count T H ω), if T i ω ≤ θ then F i else 0 := by
  have hc := (count_path_geometry T ω hmono htop).1
  have hN : count T θ ω ≤ count T H ω := by
    by_contra! h
    exact Nat.lt_irrefl _ ((hc _ H).1 (((hc _ θ).2 h).trans hθ))
  calc
    _ = ∑ i ∈ Finset.range (count T θ ω), if T i ω ≤ θ then F i else 0 :=
      Finset.sum_congr rfl fun i hi => (if_pos ((hc i θ).2 (Finset.mem_range.1 hi))).symm
    _ = _ := Finset.sum_subset (Finset.range_subset_range.2 hN) (fun i _ h =>
      if_neg (fun hi => h (Finset.mem_range.2 ((hc i θ).1 hi))))

private theorem measurable_finite_arrival_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (F : ℕ → Ω → ℝ) (hF : ∀ i, Measurable (F i)) :
    Measurable (fun ω => ∑ i ∈ Finset.range (count T H ω), F i ω) := by
  have hm : Measurable (count T H) := (hT.2.2.2.2.1 H).mono (𝓕.le H) le_rfl
  have he (ω : Ω) : (∑ i ∈ Finset.range (count T H ω), F i ω) =
      ∑' i, if i < count T H ω then F i ω else 0 := by
    rw [tsum_eq_sum (s := Finset.range (count T H ω))]
    · exact Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.1 hi)).symm
    · exact fun i hi => if_neg (mt Finset.mem_range.2 hi)
  have H : (fun ω => ∑ i ∈ Finset.range (count T H ω), F i ω) =
      (fun ω => ∑' i, if i < count T H ω then F i ω else 0) := funext he
  rw [H]
  apply Measurable.tsum
  intro i
  exact (hF i).ite (measurableSet_lt measurable_const hm) measurable_const

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (θ : Ω → ℝ≥0) (hθ : Measurable θ) (H : ℝ≥0) (hθH : ∀ ω, θ ω ≤ H)
    (F : ℕ → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ᵐ ω ∂P, ∀ i, T i ω ≤ θ ω → ‖F i ω‖ ≤ M) :
    Integrable (fun ω => ∑ i ∈ Finset.range (count T (θ ω) ω), F i ω) P := by
  let G := fun i ω => if T i ω ≤ θ ω then F i ω else 0
  have he (ω : Ω) : (∑ i ∈ Finset.range (count T (θ ω) ω), F i ω) =
      ∑ i ∈ Finset.range (count T H ω), G i ω :=
    closed_arrival_sum_eq_horizon_gate T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
      (θ ω) H (hθH ω) (fun i => F i ω)
  have he' : (fun ω => ∑ i ∈ Finset.range (count T (θ ω) ω), F i ω) =
      (fun ω => ∑ i ∈ Finset.range (count T H ω), G i ω) := funext he
  rw [he']
  refine ((observation_count_real_integrable L r T hT H).const_mul M).mono' ?_ ?_
  · exact (measurable_finite_arrival_sum L r T hT H G (fun i =>
      (hF i).ite (measurableSet_le (hT.2.1 i) hθ) measurable_const)).aestronglyMeasurable
  · filter_upwards [hBound] with ω hb
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range (count T H ω), M := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : T i ω ≤ θ ω
        · exact by simpa only [G,if_pos h] using hb i h
        · simpa only [G,if_neg h,norm_zero] using hM
      _ = _ := by simp [mul_comm]
