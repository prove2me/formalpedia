-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.stationaryIntegrableSequenceSublinear
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:01:36.36985+00:00
-- url     : https://prove2.me/submissions/f49baab5-0be8-4ebe-a04e-29a60c5063f5

import Mathlib
import Mathlib.Probability.StrongLaw
import Theorems.hex_7e.hex_c6.Thm_thm_5_8
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → Real)
    (hm : ∀ n, AEMeasurable (M n) P)
    (hl : ∀ n, P.map (M n) = P.map (M 0))
    (hi : Integrable (M 0) P) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => M n w / (n : Real)) atTop (nhds 0) := by
  have hSum : ∀ k : Nat, (∑' n : Nat, P {w | ((k : Real)+1)⁻¹ * (n : Real) ≤ |M n w|}) ≠ ⊤ := by
    intro k
    let c : ℝ := (k : ℝ) + 1
    have hc : 0 < c := by dsimp [c]; positivity
    let Y : Omega → ℝ := fun w => c * |M 0 w| + 1
    have hy : Integrable Y P := hi.abs.const_mul c |>.add (integrable_const 1)
    let : MeasureSpace Omega := { ‹MeasurableSpace Omega› with volume := P }
    have : IsProbabilityMeasure (volume : Measure Omega) := inferInstanceAs (IsProbabilityMeasure P)
    have hnonneg : 0 ≤ Y := fun w => by dsimp [Y]; positivity
    have ht : (∑' n : ℕ, P {w | Y w ∈ Ioi (n : ℝ)}) < ⊤ :=
      ProbabilityTheory.tsum_prob_mem_Ioi_lt_top hy hnonneg
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) ht
    let B : Set ℝ := {z | c⁻¹ * (n : ℝ) ≤ |z|}
    have hB : MeasurableSet B := measurableSet_le measurable_const measurable_id.abs
    change P (M n ⁻¹' B) ≤ P {w | Y w ∈ Ioi (n : ℝ)}
    rw [← Measure.map_apply_of_aemeasurable (hm n) hB, hl n,
      Measure.map_apply_of_aemeasurable (hm 0) hB]
    apply measure_mono
    intro w hw
    change c⁻¹ * (n : ℝ) ≤ |M 0 w| at hw
    change (n : ℝ) < c * |M 0 w| + 1
    have hh := mul_le_mul_of_nonneg_left hw hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh
    linarith
  have hEvent (k : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n in (atTop : Filter ℕ),
        ¬ (|M n ω| ≥
          ((k : ℝ) + 1)⁻¹ * (n : ℝ)) := by
    let A : ℕ → Set Omega := fun n =>
      {ω | ((k : ℝ) + 1)⁻¹ * (n : ℝ) ≤
          |M n ω|}
    have hz : P (limsup A atTop) = 0 := thm_5_8 P A (hSum k)
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hae] with ω hω
    have hnot : ∀ᶠ n in (atTop : Filter ℕ), ω ∉ A n :=
      Filter.not_frequently.mp
        (by simpa only [mem_limsup_iff_frequently_mem] using hω)
    simpa only [A, Set.mem_ofPred_eq] using hnot
  have hAll :
      ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in (atTop : Filter ℕ),
        ¬ (|M n ω| ≥
          ((k : ℝ) + 1)⁻¹ * (n : ℝ)) :=
    eventually_countable_forall.mpr hEvent
  filter_upwards [hAll] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹)
      atTop (nhds (0 : ℝ)) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨k, hk⟩ :
      ∃ k : ℕ, ((k : ℝ) + 1)⁻¹ < ε :=
    (hlim.eventually (isOpen_Iio.mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω k)
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn_nat : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_nat
  have hbound : |M n ω| <
      ((k : ℝ) + 1)⁻¹ * (n : ℝ) :=
    lt_of_not_ge (hN n (le_trans (le_max_left N 1) hn))
  have hbound' : |M n ω| <
      ε * (n : ℝ) :=
    lt_of_lt_of_le hbound
      (mul_le_mul_of_nonneg_right hk.le hn0.le)
  have hratio :
      |M n ω / (n : ℝ)| < ε := by
    rw [abs_div, abs_of_pos hn0]
    exact (div_lt_iff₀ hn0).mpr hbound'
  simpa only [Real.dist_eq, sub_zero] using hratio
