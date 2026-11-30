-- Prove2me | solution 1 for Erdos274.mertensProd_le_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:20.507146+00:00
-- url     : https://prove2.me/submissions/b406b225-4195-4e2b-8406-0488083c9022

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Theorems.hex_95.hex_b4.Thm_Erdos274_mertensProd_le_of_subset_two_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {Q Q' : Finset ℕ} (hQ' : ∀ q ∈ Q', q.Prime)
    (hsub : Q ⊆ Q') : mertensProd Q ≤ mertensProd Q' :=
  mertensProd_le_of_subset_two_le (fun q hq ↦ (hQ' q hq).two_le) hsub
end Erdos274
