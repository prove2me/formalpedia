-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_unbounded_when_grey_tail_diverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:57:10.39562+00:00
-- url     : https://prove2.me/submissions/5a291cea-cf68-43b7-b378-8899cd86155c

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_f0.hex_bb.Thm_Kyprianou_Ch10_Grey_positive_strip_descent_budget
import Theorems.hex_80.hex_c6.Thm_Kyprianou_Ch10_Grey_bounded_reciprocal_truncations_bound_tail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity)

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∃ a : ℝ, ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (hG : ¬ GreyAtInfinity T) (t : Time) :
    Tendsto (u (t : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 (fun c => ?_)
  obtain ⟨A,hA⟩ := hpos
  let a : ℝ := max (max A c) 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hca : c ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have hAa : A ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  by_contra h
  have hB : ∀ b > a, (∫ v in a..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ (t : ℝ) := by
    intro b hb
    let β : Time := Real.toNNReal b
    have hβ : (β : ℝ) = b := Real.coe_toNNReal _ (ha.trans hb).le
    have hex : ∃ θ : Time, β ≤ θ ∧ u (t : ℝ) θ < c := by
      by_contra hn
      push Not at hn
      exact h (eventually_ge_atTop β |>.mono fun θ hθ => hn θ hθ)
    obtain ⟨θ,hβθ,hθ⟩ := hex
    have hβθ' : b ≤ (θ : ℝ) := by rw [← hβ]; exact_mod_cast hβθ
    exact Kyprianou.Ch10.Grey.positive_strip_descent_budget T u hu θ t.coe_nonneg
      hb hβθ' (hθ.le.trans hca) hψ.continuousOn (fun v hv => hA v (hAa.trans hv.1))
  have bound := Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail T hψ
    (fun v hv => hA v (hAa.trans hv)) hB
  let α := Real.toNNReal a
  have hα : (α : ℝ) = a := Real.coe_toNNReal _ ha.le
  apply hG
  refine ⟨α, Real.toNNReal_pos.mpr ha, ?_⟩
  rw [hα]
  exact lt_of_le_of_lt bound ENNReal.ofReal_lt_top
