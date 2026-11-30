-- Prove2me | solution 1 for GlobalTheory.OddFrame.isMF_coe_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:23.249824+00:00
-- url     : https://prove2.me/submissions/3cae8b54-2576-417e-b8fb-35772a7b2b92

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
theorem _root_.solution {k : ℤ} (f : ModularForm 𝒮ℒ k) : IsMF ⊤ k f := ⟨fun γ _ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩, ModularFormClass.holo f,
    fun x => ModularFormClass.bdd_at_infty_slash f x⟩
end GlobalTheory.OddFrame
