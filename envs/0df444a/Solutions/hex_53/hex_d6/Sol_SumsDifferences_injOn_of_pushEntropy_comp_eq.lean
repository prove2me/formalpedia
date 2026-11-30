-- Prove2me | solution 1 for SumsDifferences.injOn_of_pushEntropy_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:19.993638+00:00
-- url     : https://prove2.me/submissions/976be55b-068d-443e-8373-715401043d32

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Theorems.hex_80.hex_bc.Thm_SumsDifferences_eq_of_pushEntropy_eq_entropy
public import Theorems.hex_85.hex_4d.Thm_SumsDifferences_pushEntropy_comp
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {f : ι → α} {ψ : α → γ}
    (heq : pushEntropy s p (fun i => ψ (f i)) = pushEntropy s p f) :
    ∀ a ∈ s.image f, ∀ b ∈ s.image f, ψ a = ψ b →
      0 < pushWeight s p f a → 0 < pushWeight s p f b → a = b := by
  classical
  have h := eq_of_pushEntropy_eq_entropy
    (t := s.image f) (ν := pushWeight s p f) (fun a _ => pushWeight_nonneg hp a)
    (ψ := ψ) (by rw [← pushEntropy_comp]; exact heq)
  exact h
end SumsDifferences
