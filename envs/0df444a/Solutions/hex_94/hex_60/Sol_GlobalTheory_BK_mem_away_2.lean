-- Prove2me | solution 2 for GlobalTheory.BK.mem_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:16.947794+00:00
-- url     : https://prove2.me/submissions/7ecd7de4-dbb9-4dfe-b82b-7aa8912cde40

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable {O K}
omit [IsUltrametricDist K] [IsUnitBall O K]
theorem solution {B : Subalgebra O K⟦X⟧} {s : B} {f : K⟦X⟧} :
    f ∈ away B s ↔ ∃ n : ℕ, (s : K⟦X⟧) ^ n * f ∈ B := by 
  exact Iff.rfl
