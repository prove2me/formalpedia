-- Prove2me | solution 2 for Ehrhart.TorusWeightedBaseAE.angularWeightedLp_aestronglyMeasurable_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:33.524796+00:00
-- url     : https://prove2.me/submissions/cf69d824-e381-4665-80d7-dbd5c8eeab28

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.TorusWeightedBaseAE
open Set Function Filter MeasureTheory Matrix
open WeightedTorusHilbert JetEnvelopeSlopeConvergence WeightedTorusDolbeault
open scoped BigOperators ENNReal InnerProductSpace Topology ContDiff
theorem solution
    {n : ℕ} {E : Type*}
    [NormedAddCommGroup E]
    {a : LogTorus n → ℝ}
    (f : MeasureTheory.Lp E 2 (angularWeightedTorusMeasure a)) :
    AEStronglyMeasurable
      (fun p : LogTorus n => f p)
      (sourceTorusBaseMeasure n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold LogTorus; try unfold sourceTorusBaseMeasure; first | fun_prop | continuity | measurability | simp_all | aesop)
