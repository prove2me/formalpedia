-- Prove2me | solution 1 for SumsDifferences.NonShannon.copyW_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:49:51.851333+00:00
-- url     : https://prove2.me/submissions/c46acdcc-fcd7-46f3-bcfc-6b9868758fe0

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_74.hex_b6.Thm_SumsDifferences_NonShannon_mem_copySet
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    {q : ι × ι} (hq : q ∈ copySet s K) : 0 ≤ copyW s p K q := by
  rw [mem_copySet] at hq
  exact div_nonneg (mul_nonneg (hp _ hq.1) (hp _ hq.2.1)) (pushWeight_nonneg hp _)
end SumsDifferences.NonShannon
