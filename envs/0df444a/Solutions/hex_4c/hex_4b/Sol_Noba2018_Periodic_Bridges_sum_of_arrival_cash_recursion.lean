-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.sum_of_arrival_cash_recursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:58:06.751121+00:00
-- url     : https://prove2.me/submissions/99772439-4a97-41a6-be46-f8c3b4287e9f

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {S E : Type*} [MeasurableSpace E]
    (K : S → Measure E) (cash : E → ℝ≥0∞) (reset : E → S)
    (F : ℕ → S → ℝ≥0∞)
    (hF : ∀ n, Measurable (fun y => F n (reset y)))
    (h₀ : ∀ x, F 0 x = ∫⁻ y, cash y ∂K x)
    (hS : ∀ n x, F (n+1) x = ∫⁻ y, F n (reset y) ∂K x) :
    let v := fun n x => ∑ j ∈ Finset.range n, F j x
    (∀ x, v 0 x = 0) ∧
    (∀ n x, v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x) ∧
    (∀ x, (∑' j, F j x) = ⨆ n, v n x) := by
  let v (n : ℕ) (x : S) := ∑ j ∈ Finset.range n, F j x
  refine ⟨fun x => by simp [v],?_,fun x => ENNReal.tsum_eq_iSup_nat⟩
  intro n x
  change v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x
  have hm : Measurable (fun y => v n (reset y)) :=
    Finset.measurable_sum _ fun i _ => hF i
  rw [lintegral_add_right _ hm]
  unfold v
  rw [Finset.sum_range_succ',h₀,lintegral_finsetSum _ (fun i _ => hF i)]
  simp_rw [hS]
  ac_rfl
