-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_quotientMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:09:41.100778+00:00
-- url     : https://prove2.me/submissions/d2099927-8f24-4542-af79-3de77a06c8f7

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_dc.hex_2b.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_eq_map_fundamentalDomainEquiv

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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : RightCosetSpace Γ → E) :
    ∫ x, h x ∂quotientMeasure Γ μ = ∫ g in fundamentalDomain Γ, h (mk Γ g) ∂μ := by
  rw [quotientMeasure_eq_map_fundamentalDomainEquiv, integral_map_equiv,
    ← integral_subtype_comap (measurableSet_fundamentalDomain Γ)]
  rfl
end GroundTheory.Automorphic.RightCosetSpace
