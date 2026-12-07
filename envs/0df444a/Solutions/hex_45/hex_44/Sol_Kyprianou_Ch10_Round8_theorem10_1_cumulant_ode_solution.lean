-- Prove2me | solution 1 for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T05:21:51.658491+00:00
-- url     : https://prove2.me/submissions/5fc66b19-2b75-4dcb-896b-a0abfae02e4c

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_62.hex_61.Thm_Kyprianou_Ch10_Grey_branching_ode_theta_slice

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- Step B5 (final assembly) of the keystone cumulant-ODE build:
`Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution`.

Given `T`, the banked θ-slice node
`Kyprianou.Ch10.Grey.branching_ode_theta_slice` (6261cf5b, Proved) supplies,
for every `θ : ℝ≥0`, a slice `v(·, θ)` with `v 0 = θ`, `v t ≥ 0` for `t ≥ 0`,
and `HasDerivWithinAt (fun s => v s) (-(psi T (toNNReal (v t)))) (Ici 0) t`
for `t ≥ 0`. Classical choice over `θ` assembles these slices into a single
`u : ℝ → Time → ℝ` by `u t θ := Classical.choose (slice T θ) t`; both
`HasCumulantODE` clauses are then verbatim the slice properties (the IC
clause is the slice's `v 0 = θ`, with `θ : ℝ≥0` coerced to `ℝ` exactly as
`HasCumulantODE` states it). Values at `t < 0` are unconstrained by
`HasCumulantODE`, so the slices are used as-is there. -/
theorem solution (T : Mechanism.Parameters) :
    ∃ (u : ℝ → Time → ℝ), Mechanism.HasCumulantODE u T := by
  classical
  have h := Kyprianou.Ch10.Grey.branching_ode_theta_slice T
  refine ⟨fun t θ => Classical.choose (h θ) t, ?_, ?_⟩
  · intro θ
    exact (Classical.choose_spec (h θ)).1
  · intro t ht θ
    exact ⟨(Classical.choose_spec (h θ)).2.1 t ht,
      (Classical.choose_spec (h θ)).2.2 t ht⟩
