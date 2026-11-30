-- Prove2me | solution 1 for GlobalTheory.DivisorDescent.exists_pow_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:46.704645+00:00
-- url     : https://prove2.me/submissions/eb464a85-da35-436b-9e94-c1a942091b09

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmodule
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.DivisorDescent
open IsDedekindDomain
open scoped nonZeroDivisors Pointwise
namespace GlobalTheory.DivisorDescent
namespace _root_.GlobalTheory.DivisorDescent
theorem _root_.solution {A : Type} [CommRing A]
    [IsDedekindDomain A] (N : ℕ)
    (hCl : ∀ c : ClassGroup A, ∃ d, c = d ^ N) (a : Ideal A) (ha : a ≠ ⊥) :
    ∃ (b : Ideal A) (x y : A), b ≠ ⊥ ∧ x ≠ 0 ∧ y ≠ 0 ∧
      Ideal.span {x} * a = Ideal.span {y} * b ^ N := by
  have ha' : a ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero ha
  obtain ⟨d, hd⟩ := hCl (ClassGroup.mk0 ⟨a, ha'⟩)
  obtain ⟨b, rfl⟩ := ClassGroup.mk0_surjective d
  rw [← map_pow, ClassGroup.mk0_eq_mk0_iff] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := hd
  exact ⟨b, x, y, nonZeroDivisors.coe_ne_zero b, hx, hy, by simpa using hxy⟩
end _root_.GlobalTheory.DivisorDescent
end GlobalTheory.DivisorDescent
