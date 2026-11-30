-- Prove2me | solution 1 for Kyprianou.Ch06.stablePositiveSmallTimeTestsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:10:46.764467+00:00
-- url     : https://prove2.me/submissions/66498825-e759-4936-a4e1-63d148bea89b

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (ts : ℕ → NNReal) (htpos : ∀ n, 0 < ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (nhds 0))
    (delta : ℝ) (hd : 0 < delta)
    (f : BoundedContinuousFunction ℝ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hzero : ∀ x, x ≤ delta → f x = 0) :
    Tendsto (fun n => (ts n : ℝ)⁻¹ * ∫ w, f (X (ts n) w) ∂P)
      atTop (nhds 0) := by
  let s : ℕ → ℝ := fun n => (ts n : ℝ) ^ alpha⁻¹
  let l : ℕ → ℝ := fun n => (s n)⁻¹
  have hspos (n : ℕ) : 0 < s n :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (htpos n)) _
  have hlpos (n : ℕ) : 0 < l n := inv_pos.mpr (hspos n)
  have hs : Tendsto s atTop (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 alpha⁻¹
      (Or.inr (inv_nonneg.mpr ha.le))).tendsto.comp ht
    simpa [s,Function.comp_def,Real.zero_rpow (inv_ne_zero ha.ne')] using h
  have hl : Tendsto l atTop atTop := by
    have hs' : Tendsto s atTop (nhdsWithin (0 : ℝ) (Ioi 0)) :=
      tendsto_inf.mpr ⟨hs,tendsto_principal.mpr (Eventually.of_forall hspos)⟩
    exact tendsto_inv_nhdsGT_zero.comp hs'
  have hpow (n : ℕ) : (l n) ^ alpha = (ts n : ℝ)⁻¹ := by
    dsimp [l,s]
    rw [← Real.rpow_neg (show 0 ≤ (ts n : ℝ) from (ts n).property) alpha⁻¹,
      ← Real.rpow_mul (by positivity : 0 ≤ (ts n : ℝ))]
    rw [show (-alpha⁻¹) * alpha = -1 by field_simp [ha.ne']]
    exact Real.rpow_neg_one _
  have hbound (n : ℕ) :
      (∫ w, f (X (ts n) w) ∂P) ≤
        ‖f‖ * Real.exp (-delta*l n) * Real.exp 1 := by
    have hfm : Integrable (fun w => f (X (ts n) w)) P := by
      apply Integrable.of_bound (f.continuous.measurable.comp (hX.1 _)).aestronglyMeasurable
      filter_upwards [] with w
      exact f.norm_coe_le_norm _
    have he : Integrable (fun w => Real.exp (l n * X (ts n) w)) P := by
      by_contra h
      have hh := hStable (ts n) (l n) (hlpos n).le
      rw [integral_undef h] at hh
      exact (Real.exp_ne_zero _ hh.symm)
    have hle : (∫ w, f (X (ts n) w) ∂P) ≤
        ∫ w, (‖f‖ * Real.exp (-delta*l n)) * Real.exp (l n * X (ts n) w) ∂P := by
      apply integral_mono_ae hfm (he.const_mul _)
      filter_upwards [] with w
      by_cases hx : X (ts n) w ≤ delta
      · rw [hzero _ hx]
        positivity
      · have hn : 0 ≤ l n * (X (ts n) w - delta) :=
          mul_nonneg (hlpos n).le (sub_nonneg.mpr (le_of_not_ge hx))
        have h1 : 1 ≤ Real.exp (-delta*l n + l n * X (ts n) w) := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hf' : f (X (ts n) w) ≤ ‖f‖ := by
          simpa [Real.norm_eq_abs,abs_of_nonneg (hf _)] using f.norm_coe_le_norm (X (ts n) w)
        calc
          _ ≤ ‖f‖ := hf'
          _ ≤ ‖f‖ * Real.exp (-delta*l n + l n * X (ts n) w) := by
            simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg f)
          _ = _ := by rw [Real.exp_add]; ring
    rw [integral_const_mul,hStable (ts n) (l n) (hlpos n).le,hpow] at hle
    rw [mul_inv_cancel₀ (NNReal.coe_pos.mpr (htpos n)).ne'] at hle
    exact hle
  have hdecay : Tendsto (fun n => (ts n : ℝ)⁻¹ *
      (‖f‖ * Real.exp (-delta*l n) * Real.exp 1)) atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero alpha delta hd).comp hl
    have h' := h.const_mul (‖f‖ * Real.exp 1)
    simp only [mul_zero] at h'
    apply h'.congr'
    filter_upwards [] with n
    rw [← hpow n]
    dsimp [Function.comp_def]
    ring
  apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (ts n).property)
    (integral_nonneg (fun w => hf _))) (fun n =>
      mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr (ts n).property)) hdecay
