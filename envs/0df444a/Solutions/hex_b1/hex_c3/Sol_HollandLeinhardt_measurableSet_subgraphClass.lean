-- Prove2me | solution 1 for HollandLeinhardt.measurableSet_subgraphClass
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:43:42.794577+00:00
-- url     : https://prove2.me/submissions/caad32fb-19f1-4356-8b7e-f92d80240e30

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
theorem solution {k : ℕ} {X : Ω → Fin g → Fin g → Bool}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (K : Finset (Fin g)) (u : IsoClass k) :
    MeasurableSet {ω | subgraphClass k X ω K = u} := by
  have hm : Measurable fun ω => induced k (X ω) K := by
    unfold induced
    split_ifs with h
    · exact measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hX _ _
    · exact measurable_const
  exact hm (Set.toFinite {A : Digraph k | (⟦A⟧ : IsoClass k) = u}).measurableSet
