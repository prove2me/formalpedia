-- Prove2me | solution 1 for Komlos.mean_sup_add_mean_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:26.281254+00:00
-- url     : https://prove2.me/submissions/c7ab1e74-c494-44f5-b7e6-51a1c3c0b752

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Theorems.hex_85.hex_19.Thm_Komlos_mean_eq_sum
public import Theorems.hex_22.hex_c2.Thm_Komlos_support_inf_subset
public import Theorems.hex_2d.hex_81.Thm_Komlos_support_sup_subset

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] [Module ℝ E] (P Q : E →₀ ℝ) :
    mean (P ⊔ Q) + mean (P ⊓ Q) = mean P + mean Q := by
  classical
  rw [mean_eq_sum (support_sup_subset (P := P) (Q := Q) subset_union_left subset_union_right),
    mean_eq_sum (support_inf_subset (P := P) (Q := Q) subset_union_left subset_union_right),
    mean_eq_sum (P := P) (s := P.support ∪ Q.support) subset_union_left,
    mean_eq_sum (P := Q) (s := P.support ∪ Q.support) subset_union_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr with x
  rw [Finsupp.sup_apply, Finsupp.inf_apply, ← add_smul, ← add_smul, add_comm, min_add_max]
end Komlos
