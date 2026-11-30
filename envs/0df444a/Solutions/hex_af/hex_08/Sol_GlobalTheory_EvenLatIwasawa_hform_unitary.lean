-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.hform_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:32.928865+00:00
-- url     : https://prove2.me/submissions/fd9c187b-a315-43a5-99a9-f9bab7e343f3

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_dd.hex_10.Thm_GlobalTheory_EvenLatIwasawa_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution {k : GL (Fin n) A} (hk : k ∈ UJ σ J) (u v : Fin n → A) :
    hform σ J (k.1 *ᵥ u) (k.1 *ᵥ v) = hform σ J u v := by
  rw [hform_mulVec]; exact congrArg (fun X => hform σ X u v) hk
end GlobalTheory.EvenLatIwasawa
