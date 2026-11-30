-- Prove2me | solution 1 for TDudley.chain_projection_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:40:47.79503+00:00
-- url     : https://prove2.me/submissions/d7193aa3-8850-4636-bfaf-152bac788028

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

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
theorem _root_.solution {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) (k : ℕ) (hk : k < L) :
  chain_projection L pi_map u k = pi_map k (chain_projection L pi_map u (k + 1)) := by
    rw [chain_projection]
    split_ifs with h
    · exact False.elim (Nat.not_le_of_lt hk h)
    · rfl
end TDudley
