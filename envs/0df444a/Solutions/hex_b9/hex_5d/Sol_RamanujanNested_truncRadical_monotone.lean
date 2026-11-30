-- Prove2me | solution 1 for RamanujanNested.truncRadical_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:13.169403+00:00
-- url     : https://prove2.me/submissions/ee7f32ca-b5b4-440b-891a-d3b7db26ea0d

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Theorems.hex_35.hex_fa.Thm_RamanujanNested_rollUp_seed_one_step_mono

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    Monotone (truncRadical a) := by
  apply monotone_nat_of_le_succ
  intro N
  exact rollUp_seed_one_step_mono N a ha
end RamanujanNested
