-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.theorem2_integer_extension_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:43.149311+00:00
-- url     : https://prove2.me/submissions/0a8725c7-d01a-4bcd-86d3-683487998676

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_12.hex_41.Def_NestedSeatAlloc_ProbCond_Model
import Definitions.hex_00.hex_53.Def_NestedSeatAlloc_IntPolicy_CLBI
import Theorems.hex_b7.hex_89.Thm_NestedSeatAlloc_IntPolicy_theorem2_prefix_extension_bridge
import Theorems.hex_72.hex_ab.Thm_NestedSeatAlloc_IntPolicy_theorem2_expRevenue_prefix_policy_irrel_lt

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

open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (k : ℕ) (p : ℕ → ℕ)
    (hM : IsSeatModel P X f) (hint : ∀ i ω, ∃ n : ℕ, X i ω = n)
    (hpos : ∀ i, 1 ≤ i → 0 < f i) (hk : 1 ≤ k)
    (hclbi : IsCLBI (expRevenue P X f (fun j => (p j : ℝ)) k))
    (h20 : ∀ j, 1 ≤ j → j ≤ k →
      InSubdiff (expRevenue P X f (fun i => (p i : ℝ)) j) (p j) (f (j + 1))) :
    ∃ n : ℕ, InSubdiff (expRevenue P X f (fun j => (p j : ℝ)) (k + 1)) n (f (k + 2)) := by
  obtain ⟨n, hn⟩ := NestedSeatAlloc.IntPolicy.theorem2_prefix_extension_bridge
    P X f k p hM hint hpos hk hclbi h20
  refine ⟨n, ?_⟩
  have hlast := hn (k + 1) (by omega) (le_refl _)
  have heq : NestedSeatAlloc.IntPolicy.expRevenue P X f
      (fun i => if i = k + 1 then (n : ℝ) else (p i : ℝ)) (k + 1) =
      NestedSeatAlloc.IntPolicy.expRevenue P X f (fun i => (p i : ℝ)) (k + 1) := by
    funext t
    apply NestedSeatAlloc.IntPolicy.theorem2_expRevenue_prefix_policy_irrel_lt
    intro i hi
    simp [ne_of_lt hi]
  simpa [heq, Nat.add_assoc] using hlast
