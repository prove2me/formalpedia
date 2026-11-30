-- Prove2me | solution 1 for GlobalTheory.T.cuspidalCharacterGLFiniteField_eq_of_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:06.338209+00:00
-- url     : https://prove2.me/submissions/ef10787f-3e0b-4522-a64c-3695bbcbacc4

import Mathlib
import Definitions.hex_62.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldEqOfModEq
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldEqOfModEqStatement
import Theorems.hex_ca.hex_e0.Thm_GlobalTheory_Shin_cusp_eq_of_modEq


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
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), (∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ m k k' a : ℕ, 0 < m → k' ≡ k * Nat.card F ^ a [MOD Nat.card F ^ m - 1] → cusp θ m k' = cusp θ m k := by
  first | (exact @GlobalTheory.Shin.cusp_eq_of_modEq) | (exact GlobalTheory.Shin.cusp_eq_of_modEq) | (intros; apply GlobalTheory.Shin.cusp_eq_of_modEq <;> assumption)
end _root_.GlobalTheory.T
