-- Prove2me | solution 1 for GlobalTheory.CuspFactor.isFactor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:18.154133+00:00
-- url     : https://prove2.me/submissions/cf968268-b80b-4e31-91d8-aea503fab807

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_82.hex_37.Thm_GlobalTheory_CuspFactor_isotypic_iff
import Theorems.hex_89.hex_19.Thm_GlobalTheory_CuspFactor_card_block
import Theorems.hex_19.hex_62.Thm_GlobalTheory_CuspFactor_blockHom_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CuspFactor
theorem _root_.solution [Finite F] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (c : ℕ) {d : ℕ}
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin d) F) W) :
    BlockProductIsomorphism.IsFactor b σ c ρ ↔ ∃ h, BlockEmbeddingFactors.HasFactor b σ c h ρ := by
  constructor
  · rintro ⟨hρ, h, H⟩
    refine ⟨(card_block b c).trans h, hρ, ?_⟩
    rw [blockHom_eq b c h ((card_block b c).trans h)] at H
    exact (isotypic_iff _ ρ hρ).1 H
  · rintro ⟨h, hρ, H⟩
    refine ⟨hρ, (card_block b c).symm.trans h, ?_⟩
    rw [blockHom_eq b c _ h]
    exact (isotypic_iff _ ρ hρ).2 H
end GlobalTheory.CuspFactor
