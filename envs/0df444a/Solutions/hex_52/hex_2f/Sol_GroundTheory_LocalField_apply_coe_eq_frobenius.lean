-- Prove2me | solution 1 for GroundTheory.LocalField.apply_coe_eq_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:05:29.327715+00:00
-- url     : https://prove2.me/submissions/27451a54-ece4-4ae5-999b-79a6a188d48d

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_3f.hex_90.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionFrobenius_inclusion
import Theorems.hex_7e.hex_1a.Thm_GroundTheory_LocalField_restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (σ : Ω ≃ₐ[K] Ω) (hσ : unramifiedDegree K Ω σ = Multiplicative.ofAdd 1)
    {L : IntermediateField K Ω} (hL : IsUnramifiedSubextension L) (y : L) :
    letI := hL.1
    σ (y : Ω) = ((frobenius K L hL.ramificationIndex_eq_one y : L) : Ω) := by
  have := hL.1
  have hr := (restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff σ).mpr hσ
  rw [← maximalUnramifiedExtensionFrobenius_inclusion hL y, ← hr]
  exact (AlgEquiv.restrictNormal_commutes σ (maximalUnramifiedExtension K Ω)
    (IntermediateField.inclusion hL.le_maximalUnramifiedExtension y)).symm
end GroundTheory.LocalField
