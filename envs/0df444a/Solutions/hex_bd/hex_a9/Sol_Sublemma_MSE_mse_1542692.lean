-- Prove2me | solution 1 for Sublemma.MSE.mse_1542692
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:48.426388+00:00
-- url     : https://prove2.me/submissions/fddf273d-b887-48ab-93a6-1b59c4474f03

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_8f.hex_3f.Def_Sublemma_Defs_mse_1542692

set_option autoImplicit false

open Sublemma.Defs.mse_1542692
open Problem

theorem part1542692 (n : ℕ) : ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold area
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem solution : (∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1-1/((n:ℝ)+1)) ∧
    HasSum area 1 := by
  refine ⟨part1542692, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold area; positivity)]
  have ht := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero] at ht
  exact ht.congr (fun n => (part1542692 n).symm)
