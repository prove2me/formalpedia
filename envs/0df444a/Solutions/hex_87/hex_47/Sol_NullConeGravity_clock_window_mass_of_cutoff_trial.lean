-- Prove2me | solution 1 for NullConeGravity.clock_window_mass_of_cutoff_trial
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:36:06.966959+00:00
-- url     : https://prove2.me/submissions/bd44b05e-fc49-4461-8bed-30936ddfd89d

import Theorems.hex_44.hex_20.Thm_NullConeGravity_finite_cutoff_clock_resolvent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory NullConeGravity Set
open scoped NNReal Topology

theorem solution
    {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (w : D.formDomain)
    (L : ℝ) (hL : 0 < L) (ℓ : ℝ≥0) (B : ℝ)
    (σ : Measure ℝ≥0) [IsFiniteMeasure σ]
    (budget : ∀ᶠ k : ℕ in atTop, cutoffClockForm D (k : ℝ) w ≤ B)
    (recovery : Tendsto (fun k : ℕ => (inner ℂ Ω
      ((finite_cutoff_clock_resolvent D hε₀ hε₁ (k : ℝ) L
        (Nat.cast_nonneg k) hL Ω hΩ).choose : H)).re)
      atTop (𝓝 (∫ u, L / (L + (u : ℝ)) ∂σ))) :
    (L + (ℓ : ℝ)) * (1 - ‖(w : H) - Ω‖ ^ 2 - B / L)
      ≤ L * σ.real univ + (ℓ : ℝ) * σ.real (Iic ℓ) := by
  have lower :
      1 - ‖(w : H) - Ω‖ ^ 2 - B / L ≤ ∫ u, L / (L + (u : ℝ)) ∂σ := by
    apply ge_of_tendsto recovery
    filter_upwards [budget] with k hk
    let result := finite_cutoff_clock_resolvent D hε₀ hε₁ (k : ℝ) L
      (Nat.cast_nonneg k) hL Ω hΩ
    have identity := result.choose_spec.1 w
    have nonneg : 0 ≤ cutoffClockForm D (k : ℝ) (w - result.choose) :=
      integral_nonneg fun _ => sq_nonneg _
    have bound := div_le_div_of_nonneg_right hk hL.le
    change _ ≤ (inner ℂ Ω (result.choose : H)).re
    linarith only [identity, bound, div_nonneg nonneg hL.le,
      sq_nonneg ‖(w : H) - (result.choose : H)‖]
  let window := Iic ℓ
  let indicator : ℝ≥0 → ℝ := window.indicator (fun _ => (ℓ : ℝ))
  have hwindow : MeasurableSet window := measurableSet_Iic
  have hindicator : Integrable indicator σ :=
    (integrable_const (ℓ : ℝ)).indicator hwindow
  have upper :
      (L + (ℓ : ℝ)) * (∫ u, L / (L + (u : ℝ)) ∂σ)
      ≤ L * σ.real univ + (ℓ : ℝ) * σ.real (Iic ℓ) := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ u : ℝ≥0, L + indicator u ∂σ := by
        apply integral_mono_of_nonneg
        · filter_upwards with u
          exact mul_nonneg (by positivity) (by positivity)
        · exact (integrable_const L).add hindicator
        · filter_upwards with u
          have hu : 0 ≤ (u : ℝ) := u.coe_nonneg
          have hpos : 0 < L + (u : ℝ) := add_pos_of_pos_of_nonneg hL hu
          change (L + (ℓ : ℝ)) * (L / (L + (u : ℝ))) ≤ L + indicator u
          rw [← mul_div_assoc]
          apply (div_le_iff₀ hpos).2
          by_cases h : u ∈ window
          · rw [show indicator u = (ℓ : ℝ) from indicator_of_mem h _]
            nlinarith [mul_nonneg (show 0 ≤ L + (ℓ : ℝ) by positivity) hu]
          · rw [show indicator u = 0 from indicator_of_notMem h _]
            have hle : (ℓ : ℝ) ≤ (u : ℝ) :=
              NNReal.coe_le_coe.mpr (le_of_not_ge h)
            nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hle)]
      _ = _ := by
        rw [integral_add (integrable_const L) hindicator, integral_const]
        change σ.real univ • L + (∫ u, window.indicator (fun _ => (ℓ : ℝ)) u ∂σ) = _
        rw [integral_indicator_const _ hwindow]
        simp only [smul_eq_mul]
        ring
  exact (mul_le_mul_of_nonneg_left lower (by positivity)).trans upper
