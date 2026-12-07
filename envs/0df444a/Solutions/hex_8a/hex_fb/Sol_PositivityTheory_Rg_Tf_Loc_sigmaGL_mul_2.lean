-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.sigmaGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:06:05.713897+00:00
-- url     : https://prove2.me/submissions/9b27e8a4-663d-4f4f-b6b6-592e8163a81a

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
theorem solution (τ τ' : E ≃ₐ[k] E) :
    (sigmaGL (τ * τ') : Monoid.End (GL n E)) = sigmaGL τ * sigmaGL τ' := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
