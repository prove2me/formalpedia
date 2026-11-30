-- Prove2me | solution 1 for NullConeOccupation.finite_states_with_boundary_sectors
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:41:10.323952+00:00
-- url     : https://prove2.me/submissions/eb6ac12c-e759-4470-b220-400fdda06aae

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Theorems.hex_a0.hex_bf.Thm_NullConeOccupation_finite_cost_sublevel

theorem solution {ι σ : Type*} [Finite σ] (d : σ → ℕ) (freq : ι → ℝ)
    (budget : σ → ℝ) (c : ℝ) (hc : 0 < c) (floor : ∀ i, c ≤ freq i)
    (modes : ∀ s, Finite {i : ι // freq i ≤ budget s}) :
    Finite ((s : σ) × (Fin (d s) ×
      {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ budget s})) := by
  letI finiteStates (s : σ) : Finite {n : ι →₀ ℕ //
      n.sum (fun i k => (k : ℝ) * freq i) ≤ budget s} :=
    NullConeOccupation.finite_cost_sublevel freq (budget s) c hc floor (modes s)
  infer_instance
