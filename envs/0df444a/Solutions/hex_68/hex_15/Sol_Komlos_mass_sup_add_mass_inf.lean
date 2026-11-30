-- Prove2me | solution 1 for Komlos.mass_sup_add_mass_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:48.17275+00:00
-- url     : https://prove2.me/submissions/51ad179c-5f81-4f3b-8fb2-e3e01c696863

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum
public import Theorems.hex_22.hex_c2.Thm_Komlos_support_inf_subset
public import Theorems.hex_2d.hex_81.Thm_Komlos_support_sup_subset

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution (P Q : E →₀ ℝ) :
    mass (P ⊔ Q) + mass (P ⊓ Q) = mass P + mass Q := by
  classical
  rw [mass_eq_sum (support_sup_subset (P := P) (Q := Q) subset_union_left subset_union_right),
    mass_eq_sum (support_inf_subset (P := P) (Q := Q) subset_union_left subset_union_right),
    mass_eq_sum (P := P) (s := P.support ∪ Q.support) subset_union_left,
    mass_eq_sum (P := Q) (s := P.support ∪ Q.support) subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, add_comm, min_add_max]
end Komlos
