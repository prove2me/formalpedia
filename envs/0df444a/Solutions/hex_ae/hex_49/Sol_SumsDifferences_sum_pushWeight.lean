-- Prove2me | solution 1 for SumsDifferences.sum_pushWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:46:29.441542+00:00
-- url     : https://prove2.me/submissions/27704f29-e461-4b63-afca-7d9249cce574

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
theorem _root_.solution [DecidableEq α] (s : Finset ι) (p : ι → ℝ) (f : ι → α) :
    ∑ a ∈ s.image f, pushWeight s p f a = ∑ i ∈ s, p i :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem f hi) p
end SumsDifferences
