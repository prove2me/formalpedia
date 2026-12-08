-- Prove2me | solution 3 for FunctorialResolution.Blowup.schemeImageIdeal_eq_ker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:27.462635+00:00
-- url     : https://prove2.me/submissions/ca5eb626-0d8f-471e-9a0f-481e5209c851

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
  | (try unfold schemeImageIdeal; try unfold ker; first | rfl | ring | abel | norm_num | simp_all | grind)
