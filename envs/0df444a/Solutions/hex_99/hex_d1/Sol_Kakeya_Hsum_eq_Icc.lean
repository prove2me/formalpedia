-- Prove2me | solution 1 for Kakeya.Hsum_eq_Icc
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:46:16.230082+00:00
-- url     : https://prove2.me/submissions/a223af6d-0aac-4129-877e-792e55f12078

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib
import Definitions.hex_53.hex_87.Def_Kakeya_RowSum_Defs

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution (N : ℕ) : Hsum N = ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  rw [Hsum]
  have hinj : Set.InjOn (fun k : ℕ => k + 1) ↑(Finset.range N) := by
    intro a _ b _ hab
    simp only at hab
    omega
  rw [← Finset.sum_image (f := fun m : ℕ => (m : ℝ)⁻¹) (g := fun k => k + 1)
    (s := Finset.range N) hinj]
  congr 1
  ext m
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hm; exact ⟨m - 1, by omega, by omega⟩
