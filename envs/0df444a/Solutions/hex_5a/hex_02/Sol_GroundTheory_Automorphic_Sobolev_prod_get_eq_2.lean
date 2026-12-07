-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.prod_get_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:49:59.518485+00:00
-- url     : https://prove2.me/submissions/3fb6539b-e232-4132-99fc-4fbfe25e7aae

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
theorem solution {M : Type*} [CommMonoid M] {X : Type*} (f : X → M) (L : List X) :
    ∏ k : Fin L.length, f (L.get k) = (L.map f).prod := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
