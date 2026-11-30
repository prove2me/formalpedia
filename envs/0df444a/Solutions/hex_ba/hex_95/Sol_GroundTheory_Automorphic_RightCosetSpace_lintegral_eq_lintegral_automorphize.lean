-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.lintegral_eq_lintegral_automorphize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:25.64247+00:00
-- url     : https://prove2.me/submissions/7df01098-2e80-462e-9c42-27f8bea9a354

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure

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
theorem _root_.solution {f : G → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ g, f g ∂μ = ∫⁻ x, MulAction.automorphize f x ∂quotientMeasure Γ μ := by
  have hF := isFundamentalDomain_fundamentalDomain Γ μ
  rw [lintegral_quotientMeasure, hF.lintegral_eq_tsum'' f, ← lintegral_tsum]
  · rfl
  · exact fun γ ↦ (hf.comp_quasiMeasurePreserving
      (measurePreserving_smul γ μ).quasiMeasurePreserving).restrict
end GroundTheory.Automorphic.RightCosetSpace
