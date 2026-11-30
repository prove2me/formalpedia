-- Prove2me | solution 1 for RamanujanNested.limitValNS_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:43.255383+00:00
-- url     : https://prove2.me/submissions/5a6c806a-c7e6-46fb-a66a-4da794e45a41

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_31.hex_5b.Thm_RamanujanNested_truncRadicalNS_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) : 1 ≤ limitValNS n N := by
  have h0 : truncRadicalNS n N 0 = (1 : ℝ) := rfl
  have hbdd : BddAbove (Set.range (truncRadicalNS n N)) := by
    refine ⟨N, ?_⟩; rintro x ⟨d, rfl⟩; exact (truncRadicalNS_bounded hn hN d).2
  rw [← h0]
  exact le_ciSup hbdd 0
end RamanujanNested
