-- Prove2me | solution 2 for FunctorialResolution.Blowup.schemeImageIdeal_eq_ker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:25.874595+00:00
-- url     : https://prove2.me/submissions/76a3e860-c75a-41bb-bd6b-c27d007c03a4

import Mathlib
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open FunctorialResolution FunctorialResolution.Blowup
noncomputable section
theorem solution {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    schemeImageIdeal f I = (I.subschemeι ≫ f).ker := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
