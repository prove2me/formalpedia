-- Prove2me | solution 1 for GlobalTheory.GfTop.units_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:19:13.137268+00:00
-- url     : https://prove2.me/submissions/68bbfe5e-2d02-44a6-971f-dea5281764b4

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP
import Theorems.hex_e0.hex_1b.Thm_GlobalTheory_GfTop_props_of_closedEmb
import Theorems.hex_95.hex_5c.Thm_P2M_GlobalTheory_GfTop_isClosedEmbedding_embedProduct__b2ab7e07f71f
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg IsDedekindDomain
open scoped TensorProduct Matrix.Norms.L2Operator RestrictedProduct
noncomputable section
open Topology
open GlobalTheory GlobalTheory.GfTop
namespace GlobalTheory.GfTop
theorem _root_.solution (A : Type*) [TopologicalSpace A] [Monoid A] [ContinuousMul A] [LocallyCompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] [SecondCountableTopology A] :
    LocallyCompactSpace Aˣ ∧ T2Space Aˣ ∧ TotallyDisconnectedSpace Aˣ ∧ SecondCountableTopology Aˣ := by
  obtain ⟨o1, o2, o3, o4⟩ := props_of_closedEmb (MulOpposite.opHomeomorph (M := A)).symm.isClosedEmbedding
  exact props_of_closedEmb (isClosedEmbedding_embedProduct' A)
end GlobalTheory.GfTop
