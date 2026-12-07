-- Prove2me | solution 2 for Ehrhart.JetEnvelopeGlobalPlurisubharmonic.sourceJointPhaseHomeomorph_spatial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:12.902405+00:00
-- url     : https://prove2.me/submissions/75313275-3d22-4e38-ac8b-9481704dc239

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.JetEnvelopeGlobalPlurisubharmonic
open Set Filter MeasureTheory Metric
open ActualJetUpperEnvelope JetEnvelopeRightDerivative
open scoped BigOperators Topology ENNReal InnerProductSpace
theorem solution {n : ℕ}
    (u : ℂ) (hu : ‖u‖ = 1)
    (q : PositiveJointLogSpace n) :
    (sourceJointPhaseHomeomorph u hu q).val.1 = q.val.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
