-- Prove2me | solution 1 for SumsDifferences.pushEntropy_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:00.080391+00:00
-- url     : https://prove2.me/submissions/5adfae4a-c98b-475b-a190-cb389cc28ba7

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Theorems.hex_85.hex_4d.Thm_SumsDifferences_pushEntropy_comp
public import Theorems.hex_09.hex_a0.Thm_SumsDifferences_pushEntropy_le_entropy
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : ι → α) (ψ : α → γ) :
    pushEntropy s p (fun i => ψ (f i)) ≤ pushEntropy s p f := by
  rw [pushEntropy_comp]
  exact pushEntropy_le_entropy (fun a _ => pushWeight_nonneg hp a) ψ
end SumsDifferences
