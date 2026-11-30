-- Prove2me | solution 1 for SumsDifferences.pushWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:46:25.094806+00:00
-- url     : https://prove2.me/submissions/f35c6892-6e5f-41db-a272-23846aaaed93

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (a : α) : 0 ≤ pushWeight s p f a :=
  Finset.sum_nonneg fun i hi => hp i (Finset.mem_filter.mp hi).1
end SumsDifferences
