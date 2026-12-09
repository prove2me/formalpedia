-- Prove2me | solution 1 for Hodge1Core.wheel_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:19:50.642858+00:00
-- url     : https://prove2.me/submissions/11913c20-55a1-4ebe-b34b-aad41896d47b

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    Nat.gcd (n + 1) (fib n) ∣ fib n :=
  Nat.gcd_dvd_right (n + 1) (fib n)
