-- Prove2me | solution 1 for Komlos.sum_gridF_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:00:00.064258+00:00
-- url     : https://prove2.me/submissions/0ba9ce82-42ac-4974-a54c-78e98dc4e316

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_15.hex_c0.Thm_Komlos_finsum_gridF_sq

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {N : ℕ} (hN : 0 < N) (m : ℤ) {K : Finset ℤ}
    (hK : Function.support (fun j ↦ gridF N (j - m)) ⊆ K) : ∑ j ∈ K, gridF N (j - m) ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact (finsum_comp_equiv (Equiv.subRight m) (f := fun j ↦ gridF N j ^ 2)).trans
      (finsum_gridF_sq hN)
  · rwa [Function.support_pow _ two_ne_zero]
end Komlos
