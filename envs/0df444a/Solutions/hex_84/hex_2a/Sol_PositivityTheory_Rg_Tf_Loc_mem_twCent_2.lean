-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.mem_twCent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:00.457353+00:00
-- url     : https://prove2.me/submissions/25f46ebb-2a43-4d08-a697-bce6a0d698e9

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
variable {G : Type*} [Group G]
theorem solution (θ : Monoid.End G) (δ g : G) : g ∈ twCent θ δ ↔ g⁻¹ * δ * θ g = δ := by 
  exact Iff.rfl
