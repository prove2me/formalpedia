-- Prove2me | solution 1 for Auto.bigH_ofReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:30.639206+00:00
-- url     : https://prove2.me/submissions/b8e91f92-2eea-4d94-ba92-76ecca90ebfb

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
    ((bigH f x : ℝ) : ℂ) = ∑ a : Fin N, ∑ b : Fin N,
      (if a = b then 0 else f a x * conj (f b x)) := by
  have hrow : ∀ a : Fin N,
      (∑ b : Fin N, (if a = b then (0:ℂ) else f a x * conj (f b x)))
        = (∑ b : Fin N, f a x * conj (f b x)) - f a x * conj (f a x) := by
    intro a
    have hb : ∀ b : Fin N, (if a = b then (0:ℂ) else f a x * conj (f b x))
        = f a x * conj (f b x) - (if a = b then f a x * conj (f b x) else 0) := by
      intro b
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_sub_distrib,
      Finset.sum_ite_eq Finset.univ a fun b ↦ f a x * conj (f b x),
      if_pos (Finset.mem_univ a)]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin N, ∑ b : Fin N, f a x * conj (f b x))
      = ((‖∑ n, f n x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (∑ a : Fin N, f a x * conj (f a x)) = ((sqFun f x ^ 2 : ℝ) : ℂ) := by
    rw [sq_sqFun, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, bigH, Complex.ofReal_sub]
end Auto
