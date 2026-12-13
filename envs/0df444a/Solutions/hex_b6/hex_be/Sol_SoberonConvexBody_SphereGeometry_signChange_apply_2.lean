-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.signChange_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.879904+00:00
-- url     : https://prove2.me/submissions/ef51d517-a2be-469d-a8ea-5d72fa016e3e

import Mathlib
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem solution (s : SignQuad) (x : V) (i : Fin 4) :
    signChange s x i = signFactor (quadPattern s i) * x i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold signChange; try unfold signFactor; try unfold quadPattern; first | rfl | simp_all | ring | omega | grind | aesop)
