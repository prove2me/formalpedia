-- Prove2me | solution 1 for Kakeya.sum_Icc_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:55:04.859487+00:00
-- url     : https://prove2.me/submissions/69479bd1-5448-452f-a02c-1957d562b019

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - (k : ℝ))⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  have hinj : Set.InjOn (fun k : ℕ => N - k) ↑(Finset.Icc 1 N) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    simp only at hab
    omega
  calc ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - (k : ℝ))⁻¹
      = ∑ k ∈ Finset.Icc 1 N, (fun m : ℕ => (m : ℝ)⁻¹) (N - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        simp only []
        rw [Nat.cast_sub hk.2]
    _ = ∑ m ∈ (Finset.Icc 1 N).image (fun k : ℕ => N - k), (m : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun m : ℕ => (m : ℝ)⁻¹) (g := fun k : ℕ => N - k)
          (s := Finset.Icc 1 N) hinj).symm
    _ ≤ ∑ m ∈ Finset.Icc 0 N, (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
        intro m hm
        simp only [Finset.mem_image, Finset.mem_Icc] at hm
        obtain ⟨k, hk, rfl⟩ := hm
        simp only [Finset.mem_Icc]
        omega
    _ = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
        have : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.cast_zero,
          inv_zero, zero_add]
