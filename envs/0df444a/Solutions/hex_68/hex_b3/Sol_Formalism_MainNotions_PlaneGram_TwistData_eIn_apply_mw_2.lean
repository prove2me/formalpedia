-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.TwistData.eIn_apply_mw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:42.377245+00:00
-- url     : https://prove2.me/submissions/1ba0f5c2-d0c3-4f12-8a3a-e4547fa32f16

import Definitions.hex_1a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_GlobalTheory
import Definitions.hex_ed.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutedExponentApplyLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K)
theorem solution (ζ : D.EM) (t : D.Tau) (a : Fin D.r) : eIn D.outP ζ (D.mw t, a) = ζ (D.mw t, a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
