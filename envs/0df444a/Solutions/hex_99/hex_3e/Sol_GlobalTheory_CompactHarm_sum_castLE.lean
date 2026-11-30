-- Prove2me | solution 1 for GlobalTheory.CompactHarm.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:45:42.765985+00:00
-- url     : https://prove2.me/submissions/079024dc-25eb-483e-b7c6-682bfd8aee96

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (hp : p ≤ k) {M : Type} [AddCommMonoid M] (f : Fin k → M)
    (hf : ∀ c : Fin k, p ≤ c → f c = 0) : ∑ c : Fin p, f (Fin.castLE hp c) = ∑ c, f c :=
  Fintype.sum_of_injective (Fin.castLE hp) (Fin.castLE_injective _) _ _
    (fun c hc => hf c (not_lt.1 fun h => hc ⟨⟨c, h⟩, rfl⟩)) fun _ => rfl
end GlobalTheory.CompactHarm
