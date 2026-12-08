-- Prove2me | solution 3 for Ehrhart.TorusStrongWeightedCutoffAdjoint.torusScalarRepresentative_eq_sourceTorusCoverPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:16:36.390592+00:00
-- url     : https://prove2.me/submissions/d72e4760-2d4e-4c4c-b066-d67880d056ef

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
  | (try unfold torusScalarRepresentative; try unfold sourceTorusCoverPoint; first | rfl | omega | ring | norm_num | simp_all | grind)
