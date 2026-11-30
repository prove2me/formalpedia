-- Prove2me | solution 1 for SumsDifferences.pushEntropy_id_eq_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:30.140025+00:00
-- url     : https://prove2.me/submissions/bd84ec40-e78f-4230-8d97-9e828b03b838

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution [DecidableEq ι] (t : Finset ι) (ν : ι → ℝ) :
    pushEntropy t ν (fun x => x) = entropy t ν := by
  classical
  simp only [pushEntropy, Finset.image_id']
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  simp only [pushWeight, Finset.filter_eq' t a, ha, if_true]
  simp
end SumsDifferences
