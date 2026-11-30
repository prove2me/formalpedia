-- Prove2me | solution 1 for RamanujanNested.truncRadicalN_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:06.893446+00:00
-- url     : https://prove2.me/submissions/b4ddba02-39e5-4fe2-9ef9-b61504de0055

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_d7.hex_67.Thm_RamanujanNested_rollUpN_seed_one_step_mono

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    Monotone (fun N => rollUpN n a 1 N) := by
  apply monotone_nat_of_le_succ
  intro N
  exact rollUpN_seed_one_step_mono n N a ha
end RamanujanNested
