-- Prove2me | solution 1 for GlobalTheory.KTypeTest.isKMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:11:59.286816+00:00
-- url     : https://prove2.me/submissions/705224b6-2902-4dbb-8001-e5b455294770

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportCharFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open scoped Classical
open GlobalTheory GlobalTheory.KTypeTest
variable {G : Type} [Group G] (K : Subgroup G) {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.KTypeTest
theorem _root_.solution (σ : Representation ℂ K U) (ρ : Representation ℂ G V) : IsKMap K σ ρ 0 := fun _ => by simp
end GlobalTheory.KTypeTest
