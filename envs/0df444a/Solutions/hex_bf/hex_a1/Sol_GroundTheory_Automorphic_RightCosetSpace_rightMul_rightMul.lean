-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.rightMul_rightMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:34:03.129186+00:00
-- url     : https://prove2.me/submissions/fb3bdd03-4f55-40b1-b0a7-63f27e93af04

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure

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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (g h : G) (x : RightCosetSpace Γ) :
    rightMul Γ h (rightMul Γ g x) = rightMul Γ (g * h) x := by
  rw [rightMul_mul]
  rfl
end GroundTheory.Automorphic.RightCosetSpace
