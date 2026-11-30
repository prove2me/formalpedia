-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.renewalCrossingProbabilitySum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:15:53.063973+00:00
-- url     : https://prove2.me/submissions/01e884de-f180-42a9-9e27-3a12ca6f7201

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (S Z : Nat → Omega → Real) (F : Measure Real) [IsProbabilityMeasure F]
    (mu : Nat → Measure Real) [∀ n, IsProbabilityMeasure (mu n)]
    (hS : ∀ n, Measurable (S n)) (hZ : ∀ n, Measurable (Z n))
    (hPair : ∀ n, P.map (fun w => (S n w,Z n w)) = (mu n).prod F)
    (c : Real) (hc : 0<c) :
    (∑' n, P {w | 0<Z n w ∧ 0≤S n w ∧ S n w≤Z n w/c}) =
      ∫⁻ x in Ioi (0:Real), (Measure.sum mu) (Icc 0 (x/c)) ∂F := by
  let A : Set (Real×Real) := {p | 0<p.2 ∧ 0≤p.1 ∧ p.1≤p.2/c}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.div_const c)))
  have hSection (x : Real) :
      (fun y : Real => (y,x)) ⁻¹' A = if 0<x then Icc 0 (x/c) else ∅ := by
    by_cases hx : 0<x
    · ext y
      simp [A,hx]
    · ext y
      simp [A,hx]
  have hMeas (n : Nat) : Measurable (fun x : Real =>
      (Ioi (0:Real)).indicator (fun x => mu n (Icc 0 (x/c))) x) := by
    have h := measurable_measure_prodMk_right (μ:=mu n) hA
    convert h using 1
    funext x
    rw [hSection]
    by_cases hx : 0<x <;> simp [hx]
  have hEach (n : Nat) :
      P {w | 0<Z n w ∧ 0≤S n w ∧ S n w≤Z n w/c} =
        ∫⁻ x in Ioi (0:Real),mu n (Icc 0 (x/c)) ∂F := by
    change P ((fun w => (S n w,Z n w)) ⁻¹' A) = _
    rw [← Measure.map_apply ((hS n).prodMk (hZ n)) hA,hPair n,
      Measure.prod_apply_symm hA,← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro x
    rw [hSection]
    by_cases hx : 0<x <;> simp [hx]
  simp_rw [hEach]
  simp_rw [← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_tsum (fun n => (hMeas n).aemeasurable)]
  apply lintegral_congr
  intro x
  by_cases hx : 0<x
  · simp [hx,Measure.sum_apply _ measurableSet_Icc]
  · simp [hx]
