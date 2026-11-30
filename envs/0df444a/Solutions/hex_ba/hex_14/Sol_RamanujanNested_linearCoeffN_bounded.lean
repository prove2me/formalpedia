-- Prove2me | solution 1 for RamanujanNested.linearCoeffN_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:12:35.188412+00:00
-- url     : https://prove2.me/submissions/b6705f5e-d616-45e2-b3cd-f3cc2b247d4f

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_1c.hex_70.Def_RamanujanNested_LinearChainNthRoot
public import Theorems.hex_9c.hex_91.Thm_RamanujanNested_rollUpN_linearCoeff_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N)
    (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧ rollUpN n (linearCoeff m N) 1 d ≤ N :=
  rollUpN_linearCoeff_bounded n hn d m N 1 hm hN (by norm_num) (by linarith)
end RamanujanNested
