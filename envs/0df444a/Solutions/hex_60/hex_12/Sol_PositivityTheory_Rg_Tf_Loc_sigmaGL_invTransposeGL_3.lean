-- Prove2me | solution 3 for PositivityTheory.Rg.Tf.Loc.sigmaGL_invTransposeGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:03.497333+00:00
-- url     : https://prove2.me/submissions/5e20de6a-a0f0-4fef-a9bc-f8542ab983c9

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
    sigmaGL τ (invTransposeGL g) = invTransposeGL (sigmaGL τ g) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sigmaGL; try unfold invTransposeGL; first | rfl | ring | abel | norm_num | simp_all | grind)
