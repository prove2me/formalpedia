-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.cappedExitPayoffLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:06.443299+00:00
-- url     : https://prove2.me/submissions/15247bd4-daa5-471a-8ff1-9518b44fb06d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ) (hq : 0 < q)
    (hH : ∀ z ≤ a, 0 ≤ H z ∧ H z ≤ H a)
    (hPath : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → Y t w ≤ a) ∧
      (∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → Y t w = a)) :
    let u := fun (n : ℕ) w => WithTop.recTopCoe (C := fun _ => ℝ≥0) n (fun t => min t n) (τ w)
    let F := fun (n : ℕ) w => Real.exp (-q * (u n w : ℝ)) * H (Y (u n w) w)
    (∀ n, Integrable (F n) P ∧ (∫ w, F n w ∂P) = H y) →
    H y = ∫ w, discountedAt q (τ w) * H a ∂P := by
  intro u F hF
  have hbd : ∀ᵐ w ∂P, ∀ n, ‖F n w‖ ≤ H a := by
    filter_upwards [hPath] with w h n
    have hz : Y (u n w) w ≤ a := by
      cases ht : τ w with
      | top =>
        apply h.1
        rw [ht]
        exact WithTop.coe_lt_top _
      | coe t =>
        have hu : u n w = min t (n : ℝ≥0) := by dsimp [u]; rw [ht]; rfl
        rcases (min_le_left t (n : ℝ≥0)).eq_or_lt with he | he
        · rw [hu, he, h.2 t ht]
        · apply h.1
          rw [hu, ht]
          exact WithTop.coe_lt_coe.mpr he
    obtain ⟨h0,h1⟩ := hH _ hz
    have he : Real.exp (-q * (u n w : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (u n w).coe_nonneg)
    change ‖Real.exp (-q * (u n w : ℝ)) * H (Y (u n w) w)‖ ≤ H a
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
    exact (mul_le_mul_of_nonneg_right he h0).trans (by simpa using h1)
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (discountedAt q (τ w) * H a)) := by
    filter_upwards [hPath] with w h
    cases ht : τ w with
    | top =>
      have hu (n : ℕ) : u n w = n := by dsimp [u]; rw [ht]; rfl
      have hex : Tendsto (fun n : ℕ => Real.exp (-q * (n : ℝ))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun u : ℝ => -q*u) atTop atBot :=
          (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hq)).mpr tendsto_id
        exact Real.tendsto_exp_atBot.comp (hneg.comp tendsto_natCast_atTop_atTop)
      change Tendsto (fun n => F n w) atTop (𝓝 (0 * H a))
      rw [zero_mul]
      apply squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using hex.mul_const (H a))
      · have hh := h.1 (u n w) (ht ▸ WithTop.coe_lt_top (u n w))
        exact mul_nonneg (Real.exp_nonneg _) (hH _ hh).1
      · have hh := h.1 (u n w) (ht ▸ WithTop.coe_lt_top (u n w))
        change Real.exp (-q * (u n w : ℝ)) * H (Y (u n w) w) ≤ _
        simpa only [hu,NNReal.coe_natCast,neg_mul] using
          mul_le_mul_of_nonneg_left (hH _ hh).2 (Real.exp_nonneg (-q*(u n w : ℝ)))
    | coe t =>
      obtain ⟨N, hN⟩ := exists_nat_ge t
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hu : u n w = t := by
        change WithTop.recTopCoe n (fun s => min s (n : ℝ≥0)) (τ w) = t
        rw [ht]
        exact min_eq_left (hN.trans (by exact_mod_cast hn))
      change discountedAt q (t : WithTop ℝ≥0) * H a = Real.exp (-q * (u n w : ℝ)) * H (Y (u n w) w)
      rw [hu, h.2 t ht]
      rfl
  have hD := tendsto_integral_of_dominated_convergence (fun _ => H a)
    (fun n => (hF n).1.aestronglyMeasurable) (integrable_const _) (fun n => hbd.mono (fun _ h => h n)) hlim
  simp_rw [fun n => (hF n).2] at hD
  exact tendsto_nhds_unique tendsto_const_nhds hD
