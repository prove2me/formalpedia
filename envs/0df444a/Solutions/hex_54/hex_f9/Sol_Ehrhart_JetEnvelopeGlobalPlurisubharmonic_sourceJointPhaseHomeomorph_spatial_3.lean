-- Prove2me | solution 3 for Ehrhart.JetEnvelopeGlobalPlurisubharmonic.sourceJointPhaseHomeomorph_spatial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:04.961325+00:00
-- url     : https://prove2.me/submissions/f0fe7c49-8496-456e-8e55-5427d3e5035d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sourceJointPhaseHomeomorph; try unfold val; try unfold q.val; first | rfl | omega | ring | norm_num | simp_all | grind)
