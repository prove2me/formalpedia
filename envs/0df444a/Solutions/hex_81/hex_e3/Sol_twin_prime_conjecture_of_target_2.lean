-- Prove2me | solution 2 for twin_prime_conjecture_of_target
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T21:25:47.491304+00:00
-- url     : https://prove2.me/submissions/a84bbb6a-b4d8-40db-9f76-21a401496b46

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic
import Definitions.hex_7e.hex_87.Def_a166944_record_core
import Theorems.hex_29.hex_be.Thm_A166944Research_unbounded_greater_twin_primes_of_target
import Mathlib.Order.Preorder.Finite


open A166944Research
theorem _root_.solution (hTarget : A166944Research.Target) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨R, hR, hp⟩ := unbounded_greater_twin_primes_of_target hTarget (M + 2)
  have h₂ : 2 ≤ R := by omega
  refine ⟨R - 2, ?_, by omega⟩
  change (R - 2).Prime ∧ ((R - 2) + 2).Prime
  exact ⟨hp.2, by simpa only [Nat.sub_add_cancel h₂] using hp.1⟩


