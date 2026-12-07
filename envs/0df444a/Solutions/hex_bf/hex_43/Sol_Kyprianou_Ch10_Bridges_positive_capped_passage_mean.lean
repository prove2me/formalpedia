-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.positive_capped_passage_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:27:39.339368+00:00
-- url     : https://prove2.me/submissions/6d1202a1-7fab-4903-9402-8c45fd8abd43

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q) (ht : 0 < t)
    (hpos : 0 < (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1}) :
    let Z := fun w => (min (t : Mass) (τ w)).toNNReal
    Measurable Z ∧ Integrable (fun w => (Z w : ℝ)) μ ∧ 0 < ∫ w, (Z w : ℝ) ∂μ := by
  let Z := fun w => (min (t : Mass) (τ w)).toNNReal
  have hZ : Measurable Z := ENNReal.measurable_toNNReal.comp (measurable_const.min hτ)
  have hfin (w : Ω) : min (t : Mass) (τ w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hco (w : Ω) : (Z w : Mass) = min (t : Mass) (τ w) :=
    ENNReal.coe_toNNReal (hfin w)
  have hBound (w : Ω) : (Z w : ℝ) ≤ (t : ℝ) := by
    have ht' : Z w ≤ t := ENNReal.coe_le_coe.mp (by rw [hco]; exact min_le_left _ _)
    exact_mod_cast ht'
  have hi : Integrable (fun w => (Z w : ℝ)) μ := by
    apply (integrable_const (t : ℝ)).mono' (NNReal.continuous_coe.measurable.comp hZ).aestronglyMeasurable
    exact Eventually.of_forall (fun w => by simpa [abs_of_nonneg (Z w).coe_nonneg] using hBound w)
  refine ⟨hZ, hi, ?_⟩
  by_contra! hn
  have h0 : (∫ w, (Z w : ℝ) ∂μ) = 0 :=
    le_antisymm hn (integral_nonneg fun w => (Z w).coe_nonneg)
  have hZ0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun w => (Z w).coe_nonneg) hi).mp h0
  have hτ0 : ∀ᵐ w ∂μ, τ w = 0 := by
    filter_upwards [hZ0] with w hw
    have hz : Z w = 0 := NNReal.coe_eq_zero.mp hw
    have hh := hco w
    rw [hz,ENNReal.coe_zero] at hh
    exact (min_eq_zero.mp hh.symm).resolve_left (ENNReal.coe_ne_zero.mpr ht.ne')
  have hk : (∫⁻ w, expNegMass q (τ w) ∂μ) = 1 := by
    rw [show (∫⁻ w, expNegMass q (τ w) ∂μ) = ∫⁻ _ : Ω, (1 : Mass) ∂μ from
      lintegral_congr_ae (hτ0.mono fun w hw => by simp [hw,expNegMass])]
    simp
  rw [Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace μ τ hτ q hq,
    hk,tsub_self] at hpos
  exact (lt_irrefl _) hpos
