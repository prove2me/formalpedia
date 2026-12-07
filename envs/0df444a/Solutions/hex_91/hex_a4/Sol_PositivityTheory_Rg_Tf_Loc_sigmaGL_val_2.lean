-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.sigmaGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:58.415252+00:00
-- url     : https://prove2.me/submissions/82e5a38f-8b74-4c26-af2c-61d00118fcfa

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
theorem solution (τ : E ≃ₐ[k] E) (g : GL n E) :
    ((sigmaGL τ g : GL n E) : Matrix n n E) = (g : Matrix n n E).map τ := by 
  rfl
