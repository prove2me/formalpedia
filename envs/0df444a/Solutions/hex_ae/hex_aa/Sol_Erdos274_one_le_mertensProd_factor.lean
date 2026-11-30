-- Prove2me | solution 1 for Erdos274.one_le_mertensProd_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:04.421123+00:00
-- url     : https://prove2.me/submissions/565dcedb-b7bc-4ce0-bedc-e0dd37896762

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {q : ℕ} (hq : q.Prime) : 1 ≤ (q : ℚ) / (q - 1) := by
  have : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith
end Erdos274
