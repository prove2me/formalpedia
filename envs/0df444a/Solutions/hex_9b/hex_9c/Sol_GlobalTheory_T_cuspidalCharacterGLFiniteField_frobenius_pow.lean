-- Prove2me | solution 1 for GlobalTheory.T.cuspidalCharacterGLFiniteField_frobenius_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:10:45.5737+00:00
-- url     : https://prove2.me/submissions/8454d145-e811-4f97-bc04-4f76e7009fb6

import Mathlib
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldFrobeniusPow
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldFrobeniusPowStatement
import Theorems.hex_b0.hex_7e.Thm_GlobalTheory_Shin_cusp_gal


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
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (t : F ≃+* F) (j : ℕ), (∀ x, t x = x ^ (ringChar F ^ j)) → ∀ (m k : ℕ) (x : GL (Fin m) F), cusp θ m k (gal (t : F →+* F) m x) = cusp θ m (k * ringChar F ^ j) x := by
  first | (exact @GlobalTheory.Shin.cusp_gal) | (exact GlobalTheory.Shin.cusp_gal) | (intros; apply GlobalTheory.Shin.cusp_gal <;> assumption)
end _root_.GlobalTheory.T
