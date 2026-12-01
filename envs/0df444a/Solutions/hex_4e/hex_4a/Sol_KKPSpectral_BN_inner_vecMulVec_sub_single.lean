-- Prove2me | solution 1 for KKPSpectral.BN.inner_vecMulVec_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:31.608214+00:00
-- url     : https://prove2.me/submissions/0ea9fcab-114b-42cb-b8cc-1f9beedac511

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_06.hex_e8.Thm_KKPSpectral_BN_inner_eq_sum
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
public import Theorems.hex_d3.hex_f5.Thm_KKPSpectral_BN_sub_single_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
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
