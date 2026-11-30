-- Prove2me | solution 1 for Komlos.one_sub_sum_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:32:10.222808+00:00
-- url     : https://prove2.me/submissions/702546e2-2e89-4912-a0ff-d49fdb59294d

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  rw [prod_one_sub_ordered]
  gcongr with i hi
  refine mul_le_of_le_one_right (h0 i hi) (prod_le_one ?_ ?_)
  · intro j hj
    exact sub_nonneg.mpr (h1 j (mem_filter.1 hj).1)
  · intro j hj
    exact sub_le_self _ (h0 j (mem_filter.1 hj).1)
end Komlos
