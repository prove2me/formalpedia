-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:22:11.891476+00:00
-- url     : https://prove2.me/submissions/d61a7d31-65c9-4df7-9db5-354bfd27bee3

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_3c.hex_aa.Thm_GroundTheory_Automorphic_RightCosetSpace_isTraceClass_integrated_conv
import Theorems.hex_cb.hex_0c.Thm_GroundTheory_Automorphic_exists_eq_conv_of_isLocallyConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TotallyDisconnectedSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (hf : IsLocallyConstant (f : G → ℂ)) :
    IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)) := by
  obtain ⟨f₁, f₂, rfl⟩ := exists_eq_conv_of_isLocallyConstant μ f hf
  exact isTraceClass_integrated_conv Γ μ f₁ f₂
end GroundTheory.Automorphic.RightCosetSpace
