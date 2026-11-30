-- Prove2me | solution 1 for GlobalTheory.T.finite_type_subrepresentation_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:14:53.692907+00:00
-- url     : https://prove2.me/submissions/6f3ffce1-6866-4a77-ba27-b79e7e0f2089

import Mathlib
import Definitions.hex_de.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeSubrepresentationExists
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeSubrepresentationExistsStatement
import Theorems.hex_df.hex_55.Thm_GlobalTheory_FinSpanSub_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D) (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), (∀ i, b i ∈ D) → (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → ∃ W : Submodule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule, ∀ u, u ∈ W ↔ (((repD ρ D K h1 hmul hst).asModuleEquiv u : D) : V) ∈ Submodule.span ℂ (Set.range b) := by
  first | exact @GlobalTheory.FinSpanSub.main | exact GlobalTheory.FinSpanSub.main | (intros; apply GlobalTheory.FinSpanSub.main <;> assumption)
end _root_.GlobalTheory.T
