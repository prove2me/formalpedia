-- Prove2me | solution 1 for GlobalTheory.T.baseChange_preimage_equiv_of_mod_regular_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:47:18.851487+00:00
-- url     : https://prove2.me/submissions/5c9bc064-9410-459b-86ae-3bf121b7249e

import Mathlib
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtensionStatement
import Theorems.hex_80.hex_a2.Thm_GlobalTheory_LatBaseChange_nonempty_tensor_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (f : A) (h : ℕ) (N : Submodule B (Fin h → B)) (L : Submodule A (Fin h → A)), IsSMulRegular B (algebraMap A B f) → (∀ x : B, ∃ (a : A) (y : B), x = algebraMap A B a + algebraMap A B f * y) → (∀ (a : A) (y : B), algebraMap A B a = algebraMap A B f * y → ∃ b, a = f * b) → (∀ y : Fin h → B, algebraMap A B f • y ∈ N) → (∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N) → Nonempty (TensorProduct A B L ≃ₗ[B] N) := by
  first | exact @GlobalTheory.LatBaseChange.nonempty_tensor_equiv | exact GlobalTheory.LatBaseChange.nonempty_tensor_equiv | (intros; apply GlobalTheory.LatBaseChange.nonempty_tensor_equiv <;> assumption)
end _root_.GlobalTheory.T
