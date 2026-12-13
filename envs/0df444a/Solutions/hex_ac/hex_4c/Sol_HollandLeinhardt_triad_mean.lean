-- Prove2me | solution 1 for HollandLeinhardt.triad_mean
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:47:37.486553+00:00
-- url     : https://prove2.me/submissions/9657e364-9fab-4b14-af1c-567efc258221

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census
import Theorems.hex_30.hex_14.Thm_HollandLeinhardt_integral_H_eq
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution (u : IsoClass 3) :
    μ[H 3 (subgraphClass 3 X) u] = g.choose 3 * pbar μ 3 (subgraphClass 3 X) u := by
  simpa using integral_H_eq μ 3 (subgraphClass 3 X) (measurableSet_subgraphClass hX) u
