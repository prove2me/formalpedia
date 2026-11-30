-- Prove2me | solution 1 for GlobalTheory.NilpFiltration.charpoly_eq_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:36:15.223659+00:00
-- url     : https://prove2.me/submissions/b586e449-b422-4ad0-bc5a-7222dc1f3590

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory GlobalTheory.NilpFiltration
namespace GlobalTheory.NilpFiltration
theorem _root_.solution {K : Type} [Field K] {A B : Type} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (φ : A ≃ₗ[K] B) (f : Module.End K A) (g : Module.End K B) (h : ∀ a, φ (f a) = g (φ a)) :
    LinearMap.charpoly f = LinearMap.charpoly g := by
  rw [← LinearEquiv.charpoly_conj φ f]
  congr 1
  ext b
  rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
end GlobalTheory.NilpFiltration
