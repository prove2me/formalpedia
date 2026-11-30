-- Prove2me | solution 1 for GlobalTheory.T.nonempty_linearEquiv_of_card_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:43.060179+00:00
-- url     : https://prove2.me/submissions/9da8965b-67df-4fd9-97d1-1ceb1e10c119

import Mathlib
import Definitions.hex_fa.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfCardHom
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_39.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfCardHomStatement
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_HomCount_nonempty_equiv_of_card_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [Ring R] (M N : Type) [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup N] [Module R N] [Finite N], (∀ (X : Type) [AddCommGroup X] [Module R X] [Finite X], Nat.card (X →ₗ[R] M) = Nat.card (X →ₗ[R] N)) → Nonempty (M ≃ₗ[R] N) := by
  first | (exact @GlobalTheory.HomCount.nonempty_equiv_of_card_hom) | (exact GlobalTheory.HomCount.nonempty_equiv_of_card_hom) | (intros; apply GlobalTheory.HomCount.nonempty_equiv_of_card_hom  <;> assumption)
end _root_.GlobalTheory.T
