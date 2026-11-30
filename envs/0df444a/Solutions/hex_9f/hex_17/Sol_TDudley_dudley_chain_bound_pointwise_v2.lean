-- Prove2me | solution 1 for TDudley.dudley_chain_bound_pointwise_v2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:39.560357+00:00
-- url     : https://prove2.me/submissions/d3d99e88-6b6c-4bdf-abb6-456d47a7ec5c

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_2b.hex_df.Thm_TDudley_dudley_chain_bound_pointwise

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
  {X : α → ℝ}
  {L : ℕ} (hL : 1 ≤ L)
  {U_seq : ℕ → Set α}
  {pi_map : ℕ → α → α}
  (hU_finite : ∀ m, (U_seq m).Finite)
  (h_chain : ∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m)
  (u : α) (hu : u ∈ U_seq L)
  (v : α) (hv : v ∈ U_seq L)
  :
  |X u - X v| ≤
  (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X x - X y|) +
  2 * ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U_seq (k + 2), |X z - X (pi_map (k + 1) z)|) := by
    convert dudley_chain_bound_pointwise hL hU_finite h_chain u hu v hv using 1
end TDudley
