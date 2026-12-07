-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GLFirstBasisOrbit.mem_riemannRochSpace_iff_regularAt_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:58.610622+00:00
-- url     : https://prove2.me/submissions/b5d3243f-85f4-43c6-a85d-3c255844d1a3

import Definitions.hex_71.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_GapAbsOf
import Definitions.hex_6f.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRiemannRochSpaceIffRegularAtEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Classical PositivityTheory.Rg.Rs
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLFirstBasisOrbit
variable {k : Type} [Field k] {n : ℕ}
theorem solution (x : Fin (n + 1) → k) : x ∈ H0 k n ↔ x 0 = 0 := by 
  exact Iff.rfl
