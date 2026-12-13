-- Prove2me | solution 1 for HollandLeinhardt.triad_variance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:48:24.831284+00:00
-- url     : https://prove2.me/submissions/a27b94dc-e2be-42d3-b36d-273d0e08c6d4

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census
import Theorems.hex_e2.hex_1f.Thm_HollandLeinhardt_variance_H
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution (u : IsoClass 3) :
    Var[H 3 (subgraphClass 3 X) u; μ] = g.choose 3 *
      (pbar μ 3 (subgraphClass 3 X) u * (1 - pbar μ 3 (subgraphClass 3 X) u) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2)) := by
  rw [variance_H μ 3 _ (measurableSet_subgraphClass hX)]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring
