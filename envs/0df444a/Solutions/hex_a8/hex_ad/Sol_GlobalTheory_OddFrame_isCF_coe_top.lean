-- Prove2me | solution 1 for GlobalTheory.OddFrame.isCF_coe_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:50.182108+00:00
-- url     : https://prove2.me/submissions/c29ff72c-d4e0-4b90-9542-1c79bf8f602e

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution {k : ℤ} (f : CuspForm 𝒮ℒ k) : IsCF ⊤ k f := ⟨fun γ _ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩, ModularFormClass.holo f,
    fun x => CuspFormClass.zero_at_infty_slash f x⟩
end GlobalTheory.OddFrame
