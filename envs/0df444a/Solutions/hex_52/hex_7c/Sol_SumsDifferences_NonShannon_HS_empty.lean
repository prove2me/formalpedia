-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:59.033525+00:00
-- url     : https://prove2.me/submissions/a14f40e4-4986-4880-9cdf-ec263688e639

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_14.hex_62.Thm_SumsDifferences_pushEntropy_le_log_card
public import Theorems.hex_5c.hex_32.Thm_SumsDifferences_pushEntropy_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) : HS s p v ∅ = 0 := by
  classical
  have h1 : HS s p v ∅ = pushEntropy s p (fun _ : ι => (0 : Fin n → G)) := by
    unfold HS; congr 1
  rw [h1]
  refine le_antisymm ?_ (pushEntropy_nonneg hp hsum)
  have := pushEntropy_le_log_card (s := s) (p := p) (f := fun _ : ι => (0 : Fin n → G))
    (t := {0}) hp hsum (fun i _ => Finset.mem_singleton_self _)
  simpa using this
end SumsDifferences.NonShannon
