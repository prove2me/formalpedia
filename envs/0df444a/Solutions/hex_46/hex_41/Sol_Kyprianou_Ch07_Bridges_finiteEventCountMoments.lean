-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.finiteEventCountMoments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:18:32.73679+00:00
-- url     : https://prove2.me/submissions/60d0b0db-573f-477c-8e3b-c9da308720c2

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (E : Nat → Set Omega) (hm : ∀ n, MeasurableSet (E n)) (I : Finset Nat) :
    let Z (w : Omega) := ∑ i ∈ I, (E i).indicator (fun _ => (1:ENNReal)) w
    Measurable Z ∧
    (∫⁻ w,Z w ∂P) = ∑ i ∈ I,P (E i) ∧
    (∫⁻ w,Z w^2 ∂P) = ∑ i ∈ I,∑ j ∈ I,P (E i ∩ E j) := by
  classical
  dsimp only
  let f (i : Nat) := (E i).indicator (fun _ : Omega => (1:ENNReal))
  have hf (i : Nat) : Measurable (f i) := measurable_const.indicator (hm i)
  have hmul (i j : Nat) : (fun w => f i w*f j w) =
      (E i∩E j).indicator (fun _ => (1:ENNReal)) := by
    funext w
    by_cases hi : w∈E i <;> by_cases hj : w∈E j <;> simp [f,hi,hj]
  change Measurable (fun w => ∑ i ∈ I,f i w) ∧
    (∫⁻ w,∑ i ∈ I,f i w ∂P)=_ ∧
    (∫⁻ w,(∑ i ∈ I,f i w)^2 ∂P)=_
  refine ⟨Finset.measurable_fun_sum _ fun i _ => hf i,?_,?_⟩
  · rw [lintegral_finsetSum _ (fun i _ => hf i)]
    exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hm i)
  · simp_rw [pow_two,Finset.sum_mul_sum]
    rw [lintegral_finsetSum (f := fun i w => ∑ j ∈ I, f i w*f j w) I
      (fun i _ => Finset.measurable_fun_sum _ fun j _ => (hf i).mul (hf j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_finsetSum (f := fun j w => f i w*f j w) I (fun j _ => (hf i).mul (hf j))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hmul]
    exact lintegral_indicator_one ((hm i).inter (hm j))
