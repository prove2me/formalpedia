-- Prove2me | solution 1 for GlobalTheory.T.classGroup_nthPower_of_congruent_points_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:22:23.337798+00:00
-- url     : https://prove2.me/submissions/c716a2b8-515d-4c06-8fe5-2d9841d8b825

import Mathlib
import Definitions.hex_cf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupNthPowerOfCongruentPointsMod
import Definitions.hex_26.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupNthPowerOfCongruentPointsModStatement
import Theorems.hex_9b.hex_b7.Thm_GlobalTheory_classGroup_nthPower_of_codim_one_mod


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
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (N : ℕ), 1 ≤ N → (∀ P₀ : Ideal A, P₀.IsMaximal → ∀ h₀ : P₀ ∈ nonZeroDivisors (Ideal A), ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal → a ∉ P → ∀ h : P ∈ nonZeroDivisors (Ideal A), ∃ d : ClassGroup A, ClassGroup.mk0 ⟨P, h⟩ = ClassGroup.mk0 ⟨P₀, h₀⟩ * d ^ N) → (∃ f : A, f ≠ 0 ∧ Module.finrank k (A ⧸ Ideal.span {f}) % N = 1 % N) → ∀ c : ClassGroup A, ∃ d, c = d ^ N := by
  first | exact @GlobalTheory.classGroup_nthPower_of_codim_one_mod | exact GlobalTheory.classGroup_nthPower_of_codim_one_mod | (intros; apply GlobalTheory.classGroup_nthPower_of_codim_one_mod <;> assumption)
end _root_.GlobalTheory.T
