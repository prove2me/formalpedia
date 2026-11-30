-- Prove2me | solution 1 for Auto.normSq_mul_normSq_signedSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:12.657036+00:00
-- url     : https://prove2.me/submissions/65ec6095-aa34-4a80-a679-73adc5a9e299

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_dc.hex_4d.Thm_Auto_signedSum_eq_sum_sign

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    ((‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 : ℝ) : ℂ)
      = ∑ j : Fin N, ∑ k : Fin N,
          ((((j : ℤ) - (i : ℤ)).sign : ℝ) : ℂ) * ((((k : ℤ) - (i : ℤ)).sign : ℝ) : ℂ) *
            ((f i x * conj (f i x)) * (f j x * conj (f k x))) := by
  have hW : signedSum f i x = -∑ j : Fin N, (((j : ℤ) - (i : ℤ)).sign : ℂ) * f j x :=
    signedSum_eq_sum_sign f i x
  have hi : ((‖f i x‖ ^ 2 : ℝ) : ℂ) = f i x * conj (f i x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hWsq : ((‖signedSum f i x‖ ^ 2 : ℝ) : ℂ)
      = signedSum f i x * conj (signedSum f i x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, hi, hWsq, hW, map_neg, map_sum]
  rw [show (-∑ j : Fin N, (((j : ℤ) - (i : ℤ)).sign : ℂ) * f j x) *
      (-∑ k : Fin N, conj ((((k : ℤ) - (i : ℤ)).sign : ℂ) * f k x))
      = (∑ j : Fin N, (((j : ℤ) - (i : ℤ)).sign : ℂ) * f j x) *
        (∑ k : Fin N, conj ((((k : ℤ) - (i : ℤ)).sign : ℂ) * f k x)) from by ring,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_intCast]
  push_cast
  ring
end Auto
