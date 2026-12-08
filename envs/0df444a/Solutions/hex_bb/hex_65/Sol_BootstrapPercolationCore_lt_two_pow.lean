-- Prove2me | solution 1 for BootstrapPercolationCore.lt_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:42:30.414753+00:00
-- url     : https://prove2.me/submissions/784dc1c7-1b36-4a07-81c8-d0d01dfd1766

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem solution (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega
