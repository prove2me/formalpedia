-- Prove2me | solution 1 for SumsDifferences.NonShannon.copyW_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:05.707805+00:00
-- url     : https://prove2.me/submissions/bde78ca9-8b2f-41d9-9292-3853014cfe6f

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_23.hex_8f.Thm_SumsDifferences_NonShannon_copy_sum_fst


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
omit [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (K : ι → G × G) : ∑ q ∈ copySet s K, copyW s p K q = 1 := by
  have := copy_sum_fst hp K (fun _ => 1)
  simp only [mul_one] at this
  rw [this, hsum]
end SumsDifferences.NonShannon
