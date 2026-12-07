-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:28:32.700196+00:00
-- url     : https://prove2.me/submissions/65cf4701-f51a-4a92-822e-73802bc58ac6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

private theorem zeroRateKillingInfinite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : Ω → Mass) (hm : Measurable ζ) (h0 : Killing.HasExponentialKilling P ζ 0) :
    ∀ᵐ w ∂P, ζ w = ⊤ := by
  have H (n : ℕ) : ∀ᵐ w ∂P, ((n : Time) : Mass) < ζ w := by
    refine (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hm)).mpr ?_
    simpa using h0 (n : Time)
  have he : ∀ᵐ w ∂P, ∀ n : ℕ, ((n : Time) : Mass) < ζ w := ae_all_iff.mpr H
  filter_upwards [he] with w hw
  by_contra hFin
  obtain ⟨n,hn⟩ := exists_nat_ge (ζ w).toNNReal
  have hLe : ζ w ≤ ((n : Time) : Mass) := by
    rw [← ENNReal.coe_toNNReal hFin,ENNReal.coe_le_coe]
    exact hn
  exact (hw n).not_ge hLe

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (T : Mechanism.Parameters) (hζ : Measurable ζ)
    (hExp : HasKilledLaplaceExponent X ζ T) (hk : T.killing = 0) :
    ∀ x : ℝ, ∀ᵐ w ∂X.law x, ζ w = ⊤ := by
  intro x
  letI := X.probability x
  apply zeroRateKillingInfinite (X.law x) ζ hζ
  intro t
  have H := hExp x t 0
  have hψ0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  simp only [NNReal.coe_zero,zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,hψ0,
    mul_zero] at H
  have hE : MeasurableSet {w | (t : Mass) < ζ w} := measurableSet_lt measurable_const hζ
  have hI : (fun w => if (t : Mass) < ζ w then (1 : Mass) else 0) =
      {w | (t : Mass) < ζ w}.indicator (1 : Ω → Mass) := by
    funext w
    by_cases hw : (t : Mass) < ζ w <;> simp [hw]
  rw [hI,lintegral_indicator_one hE] at H
  simpa using H
