-- Prove2me | solution 1 for SumsDifferences.pushEntropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:05.13764+00:00
-- url     : https://prove2.me/submissions/f0346e6e-61ff-4cec-b61f-d7c98e2ea27a

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Theorems.hex_6f.hex_a9.Thm_SumsDifferences_pushWeight_le_one
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ pushEntropy s p f :=
  Finset.sum_nonneg fun a _ =>
    Real.negMulLog_nonneg (pushWeight_nonneg hp a) (pushWeight_le_one hp hsum a)
end SumsDifferences
