-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GLFirstBasisOrbit.mem_riemannRochSpace_iff_regularAt_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:27.081964+00:00
-- url     : https://prove2.me/submissions/95067340-ccd9-4afb-958a-6faef9cbacaa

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
