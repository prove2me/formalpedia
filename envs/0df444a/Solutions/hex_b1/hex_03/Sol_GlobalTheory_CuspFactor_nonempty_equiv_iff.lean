-- Prove2me | solution 1 for GlobalTheory.CuspFactor.nonempty_equiv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:39:35.933645+00:00
-- url     : https://prove2.me/submissions/92262cef-60a7-4f34-a9a5-c9f22ed04980

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct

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
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CuspFactor
theorem _root_.solution (ρ : Representation ℂ G W) (ρ' : Representation ℂ G W') :
    Nonempty (ρ.Equiv ρ') ↔ Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] ρ'.asModule) :=
  ⟨fun ⟨e⟩ => ⟨LinearEquiv.ofBijective (IntertwiningMap.equivLinearMapAsModule ρ ρ' e.toIntertwiningMap)
      e.toLinearEquiv.bijective⟩,
    fun ⟨e⟩ => ⟨((IntertwiningMap.equivLinearMapAsModule ρ ρ').symm e.toLinearMap).ofBijective e.bijective⟩⟩
end GlobalTheory.CuspFactor
