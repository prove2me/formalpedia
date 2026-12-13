-- Prove2me | solution 2 for Ehrhart.BergmanJetLocalGrowth.continuous_momentLocalCoverPotential
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:49.397801+00:00
-- url     : https://prove2.me/submissions/c66b1820-12f7-4832-abe0-e7ffca56a4c6

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetLocalGrowth
open Set Function Filter MeasureTheory Module Metric Asymptotics
open BergmanMonomials BergmanDiagonalBasisIndependence GlobalBergmanKernelBound AdaptedBergmanBasis
open MomentOptimizer MomentFirstVariation MomentTargetGeodesic MomentRegularity MomentWeakBergman
open BergmanJetBasis MomentWeakGlobalKernel BergmanJetGeodesic BergmanJetProfileBridge
open BergmanJetRealGeodesic JetEnvelopeLocalGrowth LaurentJetMultiplicityBridge
open scoped BigOperators Topology ENNReal InnerProductSpace
theorem solution
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K) :
    Continuous (momentLocalCoverPotential K F) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold momentLocalCoverPotential; first | fun_prop | continuity | measurability | simp_all | aesop)
