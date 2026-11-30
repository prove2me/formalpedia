-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.trace_integrated_eq_integral_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:41.599235+00:00
-- url     : https://prove2.me/submissions/9cd434d6-a573-4465-8ca6-bda3ec2b118b

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_ad.hex_f3.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_rightRegularRep_eq_kernelOperator
import Theorems.hex_05.hex_ef.Thm_GroundTheory_Automorphic_RightCosetSpace_kernelOperator_eq_contKernelOp
import Theorems.hex_36.hex_b7.Thm_GroundTheory_Automorphic_trace_contKernelOp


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
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (hf : IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) :
    trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)) =
      ∫ x, quotientKernel Γ f (x, x) ∂quotientMeasure Γ μ := by
  rw [integrated_rightRegularRep_eq_kernelOperator, kernelOperator_eq_contKernelOp] at hf ⊢
  exact trace_contKernelOp _ _ hf
end GroundTheory.Automorphic.RightCosetSpace
