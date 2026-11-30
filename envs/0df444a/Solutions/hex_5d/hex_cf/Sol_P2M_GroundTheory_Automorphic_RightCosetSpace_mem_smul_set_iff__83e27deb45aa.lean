-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:13.564707+00:00
-- url     : https://prove2.me/submissions/9b5ef511-2035-47f8-be9c-375924812713

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric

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
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (a y : G) (s : Set G) : y ∈ a • s ↔ a⁻¹ * y ∈ s := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
end GroundTheory.Automorphic.RightCosetSpace
