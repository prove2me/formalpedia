-- Prove2me | solution 1 for GlobalTheory.KCoh.tw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:40:55.644551+00:00
-- url     : https://prove2.me/submissions/1a31ce44-5de9-4cf5-9ca6-c4980a803b17

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KCoh
variable {R : Type*} [CommRing R] {G : Type*} [Group G]
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
namespace GlobalTheory.KCoh
theorem _root_.solution (χ : G →* Rˣ) (ρ : Representation R G M) (g : G) (m : M) :
    tw χ ρ g m = (χ g : R) • ρ g m := rfl
end GlobalTheory.KCoh
