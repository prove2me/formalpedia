-- Prove2me | solution 1 for SumsDifferences.pushEntropy_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.510046+00:00
-- url     : https://prove2.me/submissions/43f8b405-b43a-460c-8f99-8c8301ccb452

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Theorems.hex_67.hex_a2.Thm_SumsDifferences_pushWeight_comp

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution (s : Finset ι) (p : ι → ℝ) (f : ι → α) (ψ : α → γ) :
    pushEntropy s p (fun i => ψ (f i)) = pushEntropy (s.image f) (pushWeight s p f) ψ := by
  classical
  simp only [pushEntropy]
  rw [Finset.image_image]
  exact Finset.sum_congr rfl fun c _ => by rw [pushWeight_comp]
end SumsDifferences
