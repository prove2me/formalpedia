-- Prove2me | solution 1 for GlobalTheory.CuspFactor.type_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:54.819045+00:00
-- url     : https://prove2.me/submissions/5ac144c5-66d4-4084-afc9-e0fc791c3732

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
theorem _root_.solution [Finite G] [Nontrivial V] (τ : Representation ℂ G V) (ρ : Representation ℂ G W)
    (ρ' : Representation ℂ G W') (h : IsIsotypicOfType (MonoidAlgebra ℂ G) τ.asModule ρ.asModule)
    (h' : IsIsotypicOfType (MonoidAlgebra ℂ G) τ.asModule ρ'.asModule) :
    Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] ρ'.asModule) := by
  have : Nontrivial τ.asModule := ‹Nontrivial V›
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule (MonoidAlgebra ℂ G) τ.asModule)
  rw [← isSimpleModule_iff_isAtom] at hS
  exact ⟨(h S).some.symm.trans (h' S).some⟩
end GlobalTheory.CuspFactor
