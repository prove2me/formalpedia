-- Prove2me | solution 1 for GlobalTheory.T.annihilator_of_directed_essentiallyEtale_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:24.582982+00:00
-- url     : https://prove2.me/submissions/cc237407-26bc-430a-a3f3-89ac168d6360

import Mathlib
import Definitions.hex_2e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfDirectedEssentiallyEtaleUnion
import Definitions.hex_39.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfDirectedEssentiallyEtaleUnionStatement
import Theorems.hex_cc.hex_27.Thm_GlobalTheory_ann_of_directed_essEtale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] (C : ι → Subalgebra R B), Monotone C → (∀ b : B, ∃ i, b ∈ C i) → (∀ i, (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime (Q.comap ((C i).val : C i →ₐ[R] B))))) → ∀ i, ∀ c ∈ C i, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C i, s ∉ Q ∧ s * c = 0 := by
  first | exact @GlobalTheory.ann_of_directed_essEtale | exact GlobalTheory.ann_of_directed_essEtale | (intros; apply GlobalTheory.ann_of_directed_essEtale <;> assumption)
end _root_.GlobalTheory.T
