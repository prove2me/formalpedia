-- Prove2me | solution 1 for TDudley.single_chain_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:34.208359+00:00
-- url     : https://prove2.me/submissions/4b8edd7a-1549-4249-9e41-128f08c9367a

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_09.hex_47.Thm_TDudley_telescoping_sum_bound
import Theorems.hex_42.hex_c2.Thm_TDudley_single_step_bound

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {L : ℕ} (hL : 1 ≤ L)
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : (k : ℕ) → U (k + 1) → U k}
  {X : α → ℝ}
  (gamma : ℕ → α)
  (h_chain : ∀ k, 1 ≤ k → k < L → ∃ (h_succ : gamma (k + 1) ∈ U (k + 1)), gamma k = pi_map k ⟨gamma (k + 1), h_succ⟩)
  :
  |X (gamma L) - X (gamma 1)| ≤ ∑ k ∈ Finset.range (L - 1), (⨆ (u : U (k + 2)), |X u - X (pi_map (k + 1) u)|) := by
    have := @telescoping_sum_bound α L hL gamma X;
    refine' le_trans this ( Finset.sum_le_sum fun k hk => _ );
    simpa using
      (single_step_bound hU_finite gamma k
        (h_chain (k + 1) (by omega) (Nat.lt_pred_iff.mp (Finset.mem_range.mp hk))))
end TDudley
