-- Prove2me | solution 1 for StabilityConjecture.periodic_hyperbolic_of_C1_stable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @SamenHossain
-- created : 2026-10-11T20:18:04.773905+00:00
-- url     : https://prove2.me/submissions/1999610b-9e79-45a1-8a28-94ff1a429e56
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bd.hex_db.Def_ClosingLemma_DiffeoCrTopology
import Definitions.hex_b3.hex_6b.Def_PughClosingLemma_nonwandering
import Definitions.hex_86.hex_42.Def_StabilityConjecture_Basic
import Theorems.hex_66.hex_ad.Thm_StabilityConjecture_mane_C1_stability
import Theorems.hex_74.hex_2f.Thm_StabilityConjecture_periodic_hyperbolic_of_hyperbolic_nonwandering

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open StabilityConjecture ClosingLemma

theorem solution {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (f : Diff n M 1) (hf : IsStructurallyStable 1 f) :
    ∀ p ∈ Function.periodicPts f, IsHyperbolicPeriodicPt f p :=
  periodic_hyperbolic_of_hyperbolic_nonwandering f (mane_C1_stability f hf).1
