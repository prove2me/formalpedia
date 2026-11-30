-- Prove2me | solution 1 for Kyprianou.Ch05.residualProbabilityVanishesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:44:27.870513+00:00
-- url     : https://prove2.me/submissions/dc81af42-afeb-43a9-a714-2e3f561fb5c9

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
/-- Residual probability exhaustion. -/
theorem solution
    (p : Real → Real) (m : Nat → Real → Real) (M : Nat → Real)
    (hp : ∀ x, 0 ≤ p x)
    (hbound : ∀ n : Nat, ∀ᶠ x : Real in atTop, p x ≤ 1-m n x)
    (hlim : ∀ n : Nat, Tendsto (m n) atTop (nhds (M n)))
    (hexhaust : ∀ e : Real, 0 < e → ∃ n : Nat, 1-e < M n) :
    Tendsto p atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨n,hn⟩ := hexhaust e he
  have hl : ∀ᶠ x : Real in atTop, 1-e < m n x :=
    tendsto_const_nhds.eventually_lt (hlim n) hn
  filter_upwards [hl,hbound n] with x hx hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp x)]
  linarith
