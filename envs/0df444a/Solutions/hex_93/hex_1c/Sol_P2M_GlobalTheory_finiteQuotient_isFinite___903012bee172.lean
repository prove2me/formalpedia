-- Prove2me | solution 1 for P2M_GlobalTheory_finiteQuotient_isFinite___903012bee172
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:58.082164+00:00
-- url     : https://prove2.me/submissions/19b7ee44-f9de-4c50-a20e-f45a8a7cdebc

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_02.hex_e2.Thm_GlobalTheory_IsAffineQuotient_isFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}
open GlobalTheory.finiteQuotient
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens ρ]
variable {S S' : Scheme.{u}} (f : X ⟶ S) (hf : ∀ g, (ρ g).hom ≫ f = f)
include hf
namespace GlobalTheory.finiteQuotient
theorem _root_.solution [LocallyOfFiniteType f] : IsFinite (π ρ) := by
  have : LocallyOfFiniteType (π ρ ≫ desc ρ f hf) := by rwa [π_desc]
  exact (isAffineQuotient ρ).isFinite (desc ρ f hf)
end GlobalTheory.finiteQuotient
