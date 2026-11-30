-- Prove2me | solution 1 for GlobalTheory.CuspFactor.span_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:51.575414+00:00
-- url     : https://prove2.me/submissions/02aa1540-3b57-4f5b-8ec9-1e61c795141f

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
theorem _root_.solution (τ : Representation ℂ G V) (ρ : Representation ℂ G W) (T : IntertwiningMap τ τ) {v : V}
    (hv : v ∈ ⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap) :
    T v ∈ ⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap := by
  have : (⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap) ≤
      (⨆ f : IntertwiningMap ρ τ, LinearMap.range f.toLinearMap).comap T.toLinearMap := by
    refine iSup_le fun f => ?_
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (T.comp f) ⟨w, rfl⟩
  exact this hv
end GlobalTheory.CuspFactor
