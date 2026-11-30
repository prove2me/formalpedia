-- Prove2me | solution 1 for GlobalTheory.T.function_field_class_group_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:41.35604+00:00
-- url     : https://prove2.me/submissions/99c26593-2689-40b4-8239-f7dc987bad0e

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowers
import Definitions.hex_00.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowersStatement
import Theorems.hex_6f.hex_39.Thm_GlobalTheory_exists_class_group_mk0_eq_mul_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ), 2 ≤ N → ∀ P₀ : Ideal A, P₀.IsMaximal → ∀ h₀ : P₀ ∈ nonZeroDivisors (Ideal A), ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal → a ∉ P → ∀ h : P ∈ nonZeroDivisors (Ideal A), ∃ d : ClassGroup A, ClassGroup.mk0 ⟨P, h⟩ = ClassGroup.mk0 ⟨P₀, h₀⟩ * d ^ N := by
  first | exact @GlobalTheory.exists_class_group_mk0_eq_mul_pow | exact GlobalTheory.exists_class_group_mk0_eq_mul_pow | (intros; apply GlobalTheory.exists_class_group_mk0_eq_mul_pow <;> assumption)
end _root_.GlobalTheory.T
