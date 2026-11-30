-- Prove2me | solution 1 for SumsDifferences.NonShannon.mem_copySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:48:02.309307+00:00
-- url     : https://prove2.me/submissions/f59ebe59-4ebd-4dc2-8e61-d4ccdcdca3a9

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {K : ι → κ} {q : ι × ι} :
    q ∈ copySet s K ↔ q.1 ∈ s ∧ q.2 ∈ s ∧ K q.1 = K q.2 := by
  simp [copySet, and_assoc]
end SumsDifferences.NonShannon
