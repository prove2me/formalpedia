-- Prove2me | solution 1 for NUS.MinimalNUS.sum_subtype_mul_eq_dot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:09:47.438505+00:00
-- url     : https://prove2.me/submissions/b42be490-d843-4247-aa27-41555939dab1

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution {R : Type*} [CommRing R] {U : Finset (Fin n)} {v : Fin n → ℤ}
    (hsupp : ∀ k, k ∉ U → v k = 0) (w : Fin n → R) :
    ∑ k : ↥U, w k.1 * ((v k.1 : ℤ) : R) = (fun k => ((v k : ℤ) : R)) ⬝ᵥ w := by
  rw [Finset.sum_coe_sort U (fun k => w k * ((v k : ℤ) : R)), dotProduct_comm]
  simp only [dotProduct]
  exact Finset.sum_subset (Finset.subset_univ U) fun k _ hk => by rw [hsupp k hk]; norm_num
end NUS.MinimalNUS
