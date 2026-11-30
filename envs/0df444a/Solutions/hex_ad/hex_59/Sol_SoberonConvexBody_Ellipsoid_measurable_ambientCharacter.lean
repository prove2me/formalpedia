-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.measurable_ambientCharacter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:15.392122+00:00
-- url     : https://prove2.me/submissions/251f4ad0-db67-4787-9991-a6b1d799dcbc

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (I : Walsh4.Index) : Measurable (ambientCharacter I) := by
  unfold ambientCharacter closedSign
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ite
  · exact measurableSet_le measurable_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 4 => ℝ) i).measurable
  · exact measurable_const
  · exact measurable_const
end SoberonConvexBody.Ellipsoid
