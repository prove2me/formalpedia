-- Prove2me | solution 1 for GlobalTheory.KTypeTest.support_charFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:12:03.128982+00:00
-- url     : https://prove2.me/submissions/9d72e7fa-a615-4aa8-ba01-68671337020f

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
theorem _root_.solution (σ : Representation ℂ K U) : Function.support (charFn K σ) ⊆ (K : Set G) := by
  intro g hg
  by_contra h
  exact hg (by simp [charFn, show g ∉ K from h])
end GlobalTheory.KTypeTest
