-- Prove2me | solution 1 for Hodge1Core.fib_div5_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:18:26.757796+00:00
-- url     : https://prove2.me/submissions/11adf519-61da-4b41-b61f-435a584d973b

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB
import Theorems.hex_ec.hex_56.Thm_Hodge1Core_fib_div5_iff_step

open Hodge1Core

theorem solution : ∀ n : Nat, fib n % 5 = 0 ↔ n % 5 = 0
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | m + 5 => by
    have hstep := fib_div5_iff_step m
    have ih := solution m
    constructor
    · intro h
      have h1 : m % 5 = 0 := ih.mp (hstep.mp h)
      omega
    · intro h
      have h1 : m % 5 = 0 := by omega
      exact hstep.mpr (ih.mpr h1)
