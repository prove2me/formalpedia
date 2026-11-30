-- Prove2me | solution 1 for GlobalTheory.KCoh.pull_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:14.504885+00:00
-- url     : https://prove2.me/submissions/b3792554-b6e6-4e6d-9f44-2a8a5d76f63f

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
theorem _root_.solution {S S' : Type*} (π : S' → S) (f : S → M) (s : S') : pull (R := R) π f s = f (π s) := rfl
end GlobalTheory.KCoh
