-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.hasSum_integral_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:12.694968+00:00
-- url     : https://prove2.me/submissions/dc72117f-3463-46b2-bca5-58967abd1545

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_97.hex_3f.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_lt_top
import Theorems.hex_71.hex_e7.Thm_GroundTheory_Automorphic_RightCosetSpace_trace_integrated_eq_integral_diag
import Theorems.hex_e6.hex_df.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_diag_eq
import Theorems.hex_4e.hex_03.Thm_GroundTheory_Automorphic_RightCosetSpace_integrableOn_conj
import Theorems.hex_b8.hex_20.Thm_GroundTheory_Automorphic_RightCosetSpace_summable_integral_norm_conj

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
    HasSum (fun γ : Γ => ∫ x in fundamentalDomain Γ, f (x⁻¹ * γ * x) ∂μ)
      (trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) := by
  have hD := (measure_fundamentalDomain_lt_top Γ μ).ne
  have hs := summable_integral_norm_conj Γ μ f
  rw [trace_integrated_eq_integral_diag Γ μ f hf, integral_diag_eq,
    ← integral_tsum_of_summable_integral_norm (fun γ : Γ => integrableOn_conj μ f (γ : G) hD) hs]
  exact (hs.of_norm_bounded fun γ => norm_integral_le_integral_norm _).hasSum
end GroundTheory.Automorphic.RightCosetSpace
