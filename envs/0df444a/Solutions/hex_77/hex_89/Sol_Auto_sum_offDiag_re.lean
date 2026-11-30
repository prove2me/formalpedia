-- Prove2me | solution 1 for Auto.sum_offDiag_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:42:34.112129+00:00
-- url     : https://prove2.me/submissions/f9d9d819-c038-4be3-b7b9-aae6b92bfb85

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∑ i : Fin N, ∑ j : Fin N, (if i = j then (0:ℝ) else (f i x * conj (f j x)).re))
      = ‖∑ n, f n x‖ ^ 2 - sqFun f x ^ 2 := by
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, (if i = j then (0:ℝ) else (f i x * conj (f j x)).re))
        = (∑ j : Fin N, (f i x * conj (f j x)).re) - (f i x * conj (f i x)).re := by
    intro i
    have hj : ∀ j : Fin N, (if i = j then (0:ℝ) else (f i x * conj (f j x)).re)
        = (f i x * conj (f j x)).re - (if i = j then (f i x * conj (f j x)).re else 0) := by
      intro j
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_sub_distrib,
      Finset.sum_ite_eq Finset.univ i fun j ↦ (f i x * conj (f j x)).re,
      if_pos (Finset.mem_univ i)]
  have hdiag : ∀ i : Fin N, (f i x * conj (f i x)).re = ‖f i x‖ ^ 2 := by
    intro i
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, (f i x * conj (f j x)).re) = ‖∑ n, f n x‖ ^ 2 := by
    have hzz : (∑ i : Fin N, ∑ j : Fin N, f i x * conj (f j x))
        = (∑ n, f n x) * conj (∑ n, f n x) := by
      rw [map_sum, Finset.sum_mul_sum]
    calc (∑ i : Fin N, ∑ j : Fin N, (f i x * conj (f j x)).re)
        = (∑ i : Fin N, ∑ j : Fin N, f i x * conj (f j x)).re := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (Complex.re_sum _ _).symm
      _ = ((∑ n, f n x) * conj (∑ n, f n x)).re := by rw [hzz]
      _ = ‖∑ n, f n x‖ ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, h2,
    Finset.sum_congr rfl fun i _ ↦ hdiag i, ← sq_sqFun]
end Auto
