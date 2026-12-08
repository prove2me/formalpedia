-- Prove2me | solution 3 for GroundTheory.Automorphic.isTraceClass_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:07.186567+00:00
-- url     : https://prove2.me/submissions/b8861cf5-1381-4705-a915-c7c79717f188

import Mathlib
import Definitions.hex_73.hex_38.Def_GroundTheory_AutomorphicForms_HilbertSchmidt
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped ENNReal InnerProductSpace InnerProduct
open ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution (T : H →L[ℂ] H) : IsTraceClass T ↔ traceNorm T < ∞ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsTraceClass; try unfold traceNorm; first | tauto | simp_all | grind | aesop)
