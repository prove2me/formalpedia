-- Prove2me | solution 1 for P2M_GlobalTheory_finiteQuotient_isOpenQuotientMap___4f46c247627f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:40:00.30952+00:00
-- url     : https://prove2.me/submissions/0b05d74a-4901-4a3f-b0aa-ed916bacc6e9

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_9f.hex_75.Thm_GlobalTheory_IsAffineQuotient_isOpenMap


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
namespace GlobalTheory.finiteQuotient
theorem _root_.solution : IsOpenQuotientMap (π ρ) := by exact ⟨(π ρ).surjective, (π ρ).continuous, (isAffineQuotient ρ).isOpenMap⟩
end GlobalTheory.finiteQuotient
