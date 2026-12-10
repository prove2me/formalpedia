-- Prove2me | solution 3 for ObliviousUnambiguousHierarchy.zeros_ne_ones
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:37:11.579677+00:00
-- url     : https://prove2.me/submissions/4595a701-132a-4916-9592-8dadc47a4ee8

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution {n : Nat} (hn : 1 ≤ n) : zeros n ≠ ones n := by
  cases n with
  | zero => omega
  | succ m =>
      intro h
      have hhead : (zeros (m + 1)).head? = (ones (m + 1)).head? := congrArg List.head? h
      simp [zeros, ones, List.replicate] at hhead
