-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_terminal_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:53:34.873678+00:00
-- url     : https://prove2.me/submissions/ac7cbded-03dc-4ee8-84d9-cc6051a04a4d

import Theorems.hex_2e.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_terminal_exponential_at_finite_cap
import Theorems.hex_ce.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_actual_infinite_forward_reciprocal_compensator
import Theorems.hex_7e.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_forward_reciprocal_compensator
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (hRight : ∀ t, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hStart : 0 < X.path 0 w) (u q : Time) (hq : 0 < (q : ℝ)) (ψ : ℝ)
    (hInv : Clock.inverse (Clock.reciprocal X.path w) (u : Mass) ≤ Levy.firstStrictNegative X.path w)
    (hBud : ∀ t : Time, (t : Mass) ≤ Clock.inverse (Clock.reciprocal X.path w) (u : Mass) →
      Clock.reciprocal X.path w t ≤ (u : Mass))
    (hEsc : kill w = ⊤ → Clock.inverse (Clock.reciprocal X.path w) (u : Mass) = ⊤ →
      Tendsto (fun s : Time => X.path s w) atTop atTop) :
    let b := min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w)
    let L (t : Time) := if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    let M (t : Time) := L t - ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))
    Tendsto (fun t : Time => M (min (t : Mass) b).toNNReal) atTop
      (𝓝 ((expNegMass q (lampertiForward X kill w u)).toReal -
        ψ * ∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s)))) := by
  let θ := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  let b := min θ (kill w)
  let L (t : Time) := if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let F (z : Mass) := z.toReal * (expNegMass q z).toReal
  let M (t : Time) := L t - ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))
  let Q := (expNegMass q (lampertiForward X kill w u)).toReal -
        ψ * ∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s))
  change Tendsto (fun t : Time => M (min (t : Mass) b).toNNReal) atTop (𝓝 Q)
  by_cases hb : b = ⊤
  · have hθ : θ = ⊤ := top_unique (hb ▸ min_le_left θ (kill w))
    have hk : kill w = ⊤ := top_unique (hb ▸ min_le_right θ (kill w))
    have hτ : Levy.firstStrictNegative X.path w = ⊤ := top_unique (hθ ▸ hInv)
    have hB (t : Time) : Clock.reciprocal X.path w t ≤ (u : Mass) :=
      hBud t (show (t : Mass) ≤ θ by rw [hθ]; exact le_top)
    have hC := Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_reciprocal_compensator X w kill hX hY u q hq hk hτ hB
    have hE := hEsc hk hθ
    have hL : Tendsto L atTop (𝓝 0) := by
      have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_const_mul_atTop_of_pos hq).mpr hE))
      simpa only [L,hk,ENNReal.coe_lt_top,if_true,Function.comp_def] using H
    have hOut : lampertiForward X kill w u = ⊤ := by
      unfold lampertiForward
      change (if kill w ≠ ⊤ ∧ kill w ≤ θ then ⊤ else _) = _
      simp [hk,hτ,← show θ = Clock.inverse (Clock.reciprocal X.path w) (u : Mass) from rfl,hθ]
    have hMC := hL.sub (hC.const_mul ψ)
    have hM : Tendsto M atTop (𝓝 Q) := by
      simpa [L,M,Q,F,expNegMass,hk,hOut] using hMC
    simpa only [hb,min_eq_left (le_top : (↑_ : Mass) ≤ ⊤),ENNReal.toNNReal_coe] using hM
  · let c := b.toNNReal
    have hc : (c : Mass) = b := ENNReal.coe_toNNReal hb
    have hbθ : (c : Mass) ≤ θ := hc.trans_le (min_le_left _ _)
    have hT := Kyprianou.Ch10.LampertiRepair.actual_forward_terminal_exponential_at_finite_cap X w kill hRight hStart c u q hc hInv
    have hC := Kyprianou.Ch10.LampertiRepair.actual_finite_forward_reciprocal_compensator X w kill hX hY c u q hq hc (hBud c hbθ) (hRight c) (hbθ.trans hInv)
    change L c = (expNegMass q (lampertiForward X kill w u)).toReal at hT
    change (∫ r in Ioc (0 : ℝ) (c : ℝ), L (Real.toNNReal r)) =
      ∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s)) at hC
    have hMQ : M c = Q := by
      change L c - ψ * (∫ r in Ioc (0 : ℝ) (c : ℝ), L (Real.toNNReal r)) = _
      rw [hT,hC]
    have hEq : ∀ᶠ t : Time in atTop, M (min (t : Mass) b).toNNReal = Q := by
      filter_upwards [eventually_ge_atTop c] with t ht
      rw [min_eq_right (hc.symm.trans_le (ENNReal.coe_le_coe.mpr ht))]
      exact hMQ
    exact tendsto_const_nhds.congr' (hEq.mono fun _ h => h.symm)
