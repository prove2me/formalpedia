-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.SobolevSpace.inner_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:22:49.542726+00:00
-- url     : https://prove2.me/submissions/15a497da-3ca5-4047-a572-abca06d5cee0

import Mathlib
import Definitions.hex_16.hex_48.Def_GroundTheory_AutomorphicForms_PartialDifferential_Sobolev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
open GroundTheory.Automorphic.Sobolev.SobolevSpace
variable {s : ℝ}
theorem solution (u v : SobolevSpace E F s) :
    inner ℂ u v = inner ℂ (bessel s u) (bessel s v) := by 
  rfl
