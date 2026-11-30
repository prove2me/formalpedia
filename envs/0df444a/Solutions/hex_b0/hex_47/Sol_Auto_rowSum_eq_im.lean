-- Prove2me | solution 1 for Auto.rowSum_eq_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:06:41.336622+00:00
-- url     : https://prove2.me/submissions/cc211f93-cbc8-4ab3-960b-1c416c8534b2

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_c9.hex_ab.Thm_Auto_imForm_antisymm
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x = (conj (f i x) *
      ((∑ j ∈ Finset.univ.filter (· < i), f j x)
        - ∑ j ∈ Finset.univ.filter (i < ·), f j x)).im := by
  have hj : ∀ j : Fin N, (conj (f i x) * f j x).im = imForm f j i x := by
    intro j
    unfold imForm
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [mul_sub, Complex.sub_im, Finset.mul_sum, Finset.mul_sum, Complex.im_sum,
    Complex.im_sum]
  simp only [hj, rowSum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ imForm_antisymm f j i x
end Auto
