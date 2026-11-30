-- Prove2me | solution 1 for RamanujanNested.truncRadicalNS_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:54.972425+00:00
-- url     : https://prove2.me/submissions/a5716308-de4e-42c3-8d33-ea50f24b274d

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_d3.hex_87.Thm_RamanujanNested_rollUpNS_altCoeffR_step_mono

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    Monotone (truncRadicalNS n N) := by
  apply monotone_nat_of_le_succ
  intro d
  exact rollUpNS_altCoeffR_step_mono hn d N hN
end RamanujanNested
