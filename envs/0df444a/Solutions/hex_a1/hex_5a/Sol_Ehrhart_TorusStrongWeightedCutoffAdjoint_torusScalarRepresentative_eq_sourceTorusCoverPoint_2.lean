-- Prove2me | solution 2 for Ehrhart.TorusStrongWeightedCutoffAdjoint.torusScalarRepresentative_eq_sourceTorusCoverPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:16.352257+00:00
-- url     : https://prove2.me/submissions/63ce3f22-88b0-4b4d-962d-94699ea4764c

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.TorusStrongWeightedCutoffAdjoint
open Set Function Filter MeasureTheory Matrix
open EqualitySaturatingKillingPaths TorusCharacters WeightedTorusHilbert JetEnvelopeRightDerivative
open ComplexKillingSaturationBridge WeightedTorusDistributionBridge WeightedDolbeaultBochnerIdentity
open MatrixTorusBochnerCoreConvergence MatrixTorusBochnerIdentity WeightedTorusDolbeault
open WeightedTorusBochner TorusWeakDolbeaultMollification TorusMollifiedBochner
open TorusWeightedAdjointMollification TorusFriedrichsCutoff TorusWeakRadialCutoffCommutator
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder Topology ContDiff Convolution
theorem solution
    {n : ℕ} (F : LogSpace n → ℂ) (q : LogTorus n) :
    torusScalarRepresentative F q = F (sourceTorusCoverPoint q) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
