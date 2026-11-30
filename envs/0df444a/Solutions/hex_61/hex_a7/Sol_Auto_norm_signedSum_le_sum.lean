-- Prove2me | solution 1 for Auto.norm_signedSum_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:01.660152+00:00
-- url     : https://prove2.me/submissions/f3e1020b-2901-47e7-b6f5-7008f508eb3e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    ‖signedSum f m x‖ ≤ ∑ n, ‖f n x‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ n ∈ Finset.univ.filter (· < m), f n x‖
      ≤ ∑ n ∈ Finset.univ.filter (· < m), ‖f n x‖ := norm_sum_le _ _
  have h2 : ‖∑ n ∈ Finset.univ.filter (m < ·), f n x‖
      ≤ ∑ n ∈ Finset.univ.filter (m < ·), ‖f n x‖ := norm_sum_le _ _
  have h3 : (∑ n ∈ Finset.univ.filter (fun n ↦ n < m), ‖f n x‖)
      + ∑ n ∈ Finset.univ.filter (fun n ↦ m < n), ‖f n x‖ ≤ ∑ n, ‖f n x‖ := by
    rw [← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      exact fun _ _ _ ↦ norm_nonneg _
    · refine Finset.disjoint_filter.mpr fun n _ hn ↦ ?_
      exact fun h ↦ absurd (hn.trans h) (lt_irrefl n)
  linarith
end Auto
