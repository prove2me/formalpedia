-- Prove2me | solution 1 for NestedSeatAlloc.ProbCond.lemma1_cond_concave
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:51.931056+00:00
-- url     : https://prove2.me/submissions/7b903556-6462-4817-b2fd-f2112c9ee850

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_12.hex_41.Def_NestedSeatAlloc_ProbCond_Model
import Definitions.hex_00.hex_53.Def_NestedSeatAlloc_IntPolicy_CLBI
import Theorems.hex_e5.hex_c4.Thm_NestedSeatAlloc_IntPolicy_corollary1_conditional_revenue_concave

set_option autoImplicit false

namespace Round5DocsTransport
open MeasureTheory ProbabilityTheory
local notation "IP" => NestedSeatAlloc.IntPolicy.revenue
local notation "PC" => NestedSeatAlloc.ProbCond.revenue
lemma revenue_eq (f p x : ℕ → ℝ) (k : ℕ) (s : ℝ) : PC f p x k s = IP f p x k s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more k ih ih2 =>
    simp only [NestedSeatAlloc.ProbCond.revenue, NestedSeatAlloc.IntPolicy.revenue]
    split_ifs <;> simp only [ih2]
lemma exp_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) :
    NestedSeatAlloc.ProbCond.expRevenue P X f p k = NestedSeatAlloc.IntPolicy.expRevenue P X f p k := by
  funext s
  unfold NestedSeatAlloc.ProbCond.expRevenue NestedSeatAlloc.IntPolicy.expRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (fun i => X i ω) k s
lemma cond_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    NestedSeatAlloc.ProbCond.condRevenue P X f p k y = NestedSeatAlloc.IntPolicy.condRevenue P X f p k y := by
  funext s
  unfold NestedSeatAlloc.ProbCond.condRevenue NestedSeatAlloc.IntPolicy.condRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (Function.update (fun i => X i ω) k y) k s
end Round5DocsTransport

open MeasureTheory ProbabilityTheory NestedSeatAlloc.ProbCond
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p) (k : ℕ) (hk : 1 ≤ k)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (expRevenue P X f p k))
    (h14 : InSubdiff (expRevenue P X f p k) (p k) (f (k + 1))) :
    ∀ y, 0 ≤ y → ConcaveOn ℝ (Set.Ici 0) (condRevenue P X f p (k + 1) y) := by
  have hMi : NestedSeatAlloc.IntPolicy.IsSeatModel P X f :=
    ⟨hM.isProb, hM.meas, hM.indep, hM.nonneg, hM.fare_strictAnti⟩
  have hpi : NestedSeatAlloc.IntPolicy.IsProtectionPolicy p := hp
  have hci : ConcaveOn ℝ (Set.Ici 0) (NestedSeatAlloc.IntPolicy.expRevenue P X f p k) := by
    simpa only [Round5DocsTransport.exp_eq] using hconc
  have hsi : NestedSeatAlloc.IntPolicy.InSubdiff (NestedSeatAlloc.IntPolicy.expRevenue P X f p k)
      (p k) (f (k + 1)) := by
    simpa only [InSubdiff, NestedSeatAlloc.IntPolicy.InSubdiff, Round5DocsTransport.exp_eq] using h14
  intro y hy
  rw [Round5DocsTransport.cond_eq]
  exact NestedSeatAlloc.IntPolicy.corollary1_conditional_revenue_concave P X f p hMi hpi k hk hci hsi y hy
