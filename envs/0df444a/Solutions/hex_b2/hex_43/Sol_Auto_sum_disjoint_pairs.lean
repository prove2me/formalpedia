-- Prove2me | solution 1 for Auto.sum_disjoint_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:37.657575+00:00
-- url     : https://prove2.me/submissions/de9c6407-a9ea-4ddf-8d34-2473199ba061

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_c7.hex_34.Thm_Auto_sum_filter_ne_pair
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (G : Fin N → Fin N → ℝ)
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 0) :
    (∑ i, ∑ j, G i j * ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), G k l)
      = (∑ i, ∑ j, G i j) ^ 2 - 4 * ∑ i, (∑ j, G i j) ^ 2
        + 2 * ∑ i, ∑ j, G i j ^ 2 := by
  set R : Fin N → ℝ := fun i ↦ ∑ j, G i j with hR
  set U : ℝ := ∑ i, R i with hU
  have hcol : ∀ j, (∑ i, G i j) = R j := by
    intro j
    simp only [hR]
    exact Finset.sum_congr rfl fun i _ ↦ hsymm i j
  -- the inner double sum, by inclusion-exclusion on the two removed indices
  have hTot : ∀ i j : Fin N,
      G i j * (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), G k l)
        = G i j * (U - 2 * R i - 2 * R j + 2 * G i j) := by
    intro i j
    rcases eq_or_ne i j with h | h
    · subst h; simp [hdiag]
    · congr 1
      have inner : ∀ k : Fin N,
          (∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), G k l) = R k - G k i - G k j :=
        fun k ↦ sum_filter_ne_pair (fun l ↦ G k l) h
      rw [Finset.sum_congr rfl fun k _ ↦ inner k,
        sum_filter_ne_pair (fun k ↦ R k - G k i - G k j) h]
      simp only [Finset.sum_sub_distrib]
      rw [hcol i, hcol j, hdiag i, hdiag j, hsymm j i]
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hTot i j]
  -- expand the resulting bilinear expression row by row
  have expand : ∀ i : Fin N, (∑ j, G i j * (U - 2 * R i - 2 * R j + 2 * G i j))
      = R i * U - 2 * (R i * R i) - 2 * (∑ j, G i j * R j) + 2 * ∑ j, G i j ^ 2 := by
    intro i
    rw [Finset.sum_congr rfl fun j _ ↦ (by ring :
      G i j * (U - 2 * R i - 2 * R j + 2 * G i j)
        = G i j * U - (2 * R i) * G i j - 2 * (G i j * R j) + 2 * G i j ^ 2)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    simp only [hR]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ expand i]
  have hswap : (∑ i, ∑ j, G i j * R j) = ∑ j, R j * R j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [hswap, ← hU]
  have hsq : ∀ j : Fin N, R j * R j = R j ^ 2 := fun j ↦ (sq (R j)).symm
  simp only [hsq]
  ring
end Auto
