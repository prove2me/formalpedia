-- Prove2me | solution 1 for GlobalTheory.LocFinIso.repD_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:48.185833+00:00
-- url     : https://prove2.me/submissions/7629f934-ae55-4272-a200-c7a006564129

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocFinIso
namespace GlobalTheory.LocFinIso
theorem _root_.solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D)
    (k : subK K h1 hmul) (x : D) : ((repD ρ D K h1 hmul hst k x : D) : V) = ρ k x := rfl
end GlobalTheory.LocFinIso
