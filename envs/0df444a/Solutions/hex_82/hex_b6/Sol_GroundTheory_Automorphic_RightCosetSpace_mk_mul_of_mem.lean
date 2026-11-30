-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.mk_mul_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:01:33.904267+00:00
-- url     : https://prove2.me/submissions/881bdfd2-85d3-4023-90bb-d5c9babe0fb8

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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {γ : G} (hγ : γ ∈ Γ) (g : G) : mk Γ (γ * g) = mk Γ g :=
  mk_smul ⟨γ, hγ⟩ g
end GroundTheory.Automorphic.RightCosetSpace
