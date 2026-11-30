-- Prove2me | solution 1 for BN.inner_vecMulVec_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:39:33.263244+00:00
-- url     : https://prove2.me/submissions/f9d2231e-6952-4552-827c-17e5304da320

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {i j : n} (hij : i ≠ j) :
    inner C (vecMulVec (e i - e j) (e i - e j)) =
      C i i + C j j - 2 * C i j := by
  rw [inner_eq_sum]
  set x := e i - e j
  simp_rw [vecMulVec_apply]
  have hx0 {a : n} (hai : a ≠ i) (haj : a ≠ j) : x a = 0 := by
    simp [x, sub_single_apply hij, hai, haj]
  have hxi : x i = 1 := by simp [x, sub_single_apply hij]
  have hxj : x j = -1 := by
    simp only [x]
    rw [sub_single_apply hij, if_neg hij.symm, if_pos rfl]
  have hpair : ({i, j} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
  have not_mem {a : n} (ha : a ∉ ({i, j} : Finset n)) : a ≠ i ∧ a ≠ j :=
    not_or.mp (by simpa [Finset.mem_insert, Finset.mem_singleton] using ha)
  have hvan_b (a : n) : ∀ b ∈ Finset.univ, b ∉ ({i, j} : Finset n) →
      C a b * (x a * x b) = 0 := by
    intro b _ hb
    obtain ⟨hbi, hbj⟩ := not_mem hb
    simp [hx0 hbi hbj]
  have hinter (a : n) :
      ∑ b, C a b * (x a * x b) = ∑ b ∈ ({i, j} : Finset n), C a b * (x a * x b) :=
    (Finset.sum_subset hpair (hvan_b a)).symm
  have hvan_a : ∀ a ∈ Finset.univ, a ∉ ({i, j} : Finset n) →
      (∑ b ∈ ({i, j} : Finset n), C a b * (x a * x b)) = 0 := by
    intro a _ ha
    obtain ⟨hai, haj⟩ := not_mem ha
    simp [hx0 hai haj]
  simp_rw [hinter]
  rw [← Finset.sum_subset hpair hvan_a, Finset.sum_pair hij]
  simp_rw [Finset.sum_pair hij, hxi, hxj]
  rw [hC.apply i j]
  ring
end BN
