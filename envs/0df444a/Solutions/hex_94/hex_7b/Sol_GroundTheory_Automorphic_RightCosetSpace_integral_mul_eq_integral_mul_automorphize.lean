-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_mul_eq_integral_mul_automorphize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:37.348118+00:00
-- url     : https://prove2.me/submissions/a6bb9937-e184-4e88-9d25-cf26a8c8907e

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_15.hex_09.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_eq_integral_automorphize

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
theorem _root_.solution {𝕜 : Type*} [RCLike 𝕜] {f : G → 𝕜}
    {φ : RightCosetSpace Γ → 𝕜} (h : Integrable (fun g ↦ φ (mk Γ g) * f g) μ) :
    ∫ g, φ (mk Γ g) * f g ∂μ = ∫ x, φ x * MulAction.automorphize f x ∂quotientMeasure Γ μ := by
  rw [integral_eq_integral_automorphize (Γ := Γ) μ h]
  have H := MulAction.automorphize_smul_left (α := Γ) f φ
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact congrFun H x
end GroundTheory.Automorphic.RightCosetSpace
