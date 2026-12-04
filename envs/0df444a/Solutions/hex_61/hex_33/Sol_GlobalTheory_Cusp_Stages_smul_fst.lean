-- Prove2me | solution 1 for GlobalTheory.Cusp.Stages.smul_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:26:00.755886+00:00
-- url     : https://prove2.me/submissions/494564f0-6d39-47f6-b6ca-a872121487ae

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] (Γ : Subgroup G) {N N' : Subgroup G}
variable {Γ} {hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N'}
namespace GlobalTheory.Cusp.Stages
theorem _root_.solution (p : pairs Γ hn) (z : N' × N) : ((p • z).1 : G) = p.1.1 * z.1 * (p.1.2 : G)⁻¹ := rfl
end GlobalTheory.Cusp.Stages
