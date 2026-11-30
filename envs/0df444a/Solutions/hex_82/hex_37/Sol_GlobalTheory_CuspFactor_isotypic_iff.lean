-- Prove2me | solution 1 for GlobalTheory.CuspFactor.isotypic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:12:56.04133+00:00
-- url     : https://prove2.me/submissions/046f53fd-7862-4884-ba6d-3658606f81df

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_f1.hex_2f.Thm_GlobalTheory_CuspFactor_spanRep_asSubmodule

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
theorem _root_.solution [Finite G] (τ : Representation ℂ G V) (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) :
    BlockProductIsomorphism.IsIsotypicOf τ ρ ↔ IsIsotypicOfType (MonoidAlgebra ℂ G) τ.asModule ρ.asModule := by
  rw [← isotypicComponent_eq_top_iff, ← spanRep_asSubmodule τ ρ hρ]
  constructor
  · intro h
    refine top_le_iff.1 fun v _ => ?_
    have : (v : V) ∈ (spanRep τ ρ).toSubmodule := by
      rw [show (spanRep τ ρ).toSubmodule = ⊤ from h]; trivial
    exact this
  · intro h
    refine top_le_iff.1 fun v _ => ?_
    have : (v : τ.asModule) ∈ (spanRep τ ρ).asSubmodule := by
      rw [h]; trivial
    exact this
end GlobalTheory.CuspFactor
