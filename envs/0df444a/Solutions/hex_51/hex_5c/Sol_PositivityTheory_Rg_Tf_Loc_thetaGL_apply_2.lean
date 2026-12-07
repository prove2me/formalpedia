-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.thetaGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:24.831905+00:00
-- url     : https://prove2.me/submissions/72f944e0-5364-44ea-b71d-695a99b0d7e0

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Tf PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
theorem solution (σ : E ≃ₐ[k] E) (J g : GL n E) :
    thetaGL σ J g = J * invTransposeGL (sigmaGL σ g) * J⁻¹ := by 
  rfl
