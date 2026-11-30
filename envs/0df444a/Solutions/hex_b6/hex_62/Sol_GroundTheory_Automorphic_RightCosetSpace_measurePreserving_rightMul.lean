-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.measurePreserving_rightMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:04.126464+00:00
-- url     : https://prove2.me/submissions/f21b3afb-9c41-4247-8e16-074bdb309927

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_02.hex_75.Thm_GroundTheory_Automorphic_RightCosetSpace_map_rightMul_quotientMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)
variable {Γ} [μ.IsMulLeftInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution [μ.IsMulRightInvariant] (g : G) :
    MeasurePreserving (rightMul Γ g) (quotientMeasure Γ μ) (quotientMeasure Γ μ) :=
  ⟨(continuous_rightMul Γ g).measurable, map_rightMul_quotientMeasure μ g⟩
end GroundTheory.Automorphic.RightCosetSpace
