-- Prove2me | solution 1 for SumsDifferences.pushWeight_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:34.227113+00:00
-- url     : https://prove2.me/submissions/e8172f88-b88c-4b23-8a54-bea5b5c30528

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {φ : ι → κ} (hinj : Set.InjOn φ s) (p : κ → ℝ)
    (f : κ → α) (a : α) :
    pushWeight (s.image φ) p f a = pushWeight s (fun i => p (φ i)) (fun i => f (φ i)) a := by
  classical
  rw [pushWeight, pushWeight, Finset.filter_image]
  refine Finset.sum_image ?_
  intro x hx y hy hxy
  exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
end SumsDifferences
