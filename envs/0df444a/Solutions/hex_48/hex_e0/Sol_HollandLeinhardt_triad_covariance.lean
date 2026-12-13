-- Prove2me | solution 1 for HollandLeinhardt.triad_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:49:11.930006+00:00
-- url     : https://prove2.me/submissions/3215a608-ddd7-4385-84e9-77be304f997f

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census
import Theorems.hex_d0.hex_86.Thm_HollandLeinhardt_covariance_H
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution {u v : IsoClass 3} (huv : u ≠ v) :
    cov[H 3 (subgraphClass 3 X) u, H 3 (subgraphClass 3 X) v; μ] = g.choose 3 *
      (-(pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v)) := by
  rw [covariance_H μ 3 _ (measurableSet_subgraphClass hX) huv]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring
