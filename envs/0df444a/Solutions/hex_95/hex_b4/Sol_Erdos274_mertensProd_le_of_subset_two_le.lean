-- Prove2me | solution 1 for Erdos274.mertensProd_le_of_subset_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:45.091457+00:00
-- url     : https://prove2.me/submissions/02e70621-a8eb-48d4-8f48-1c24cccf971f

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Theorems.hex_03.hex_0b.Thm_Erdos274_one_le_mertensProd_factor_of_two_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {Q Q' : Finset ℕ} (hQ' : ∀ q ∈ Q', 2 ≤ q)
    (hsub : Q ⊆ Q') : mertensProd Q ≤ mertensProd Q' := by
  have hrest : 1 ≤ ∏ q ∈ Q' \ Q, (q : ℚ) / (q - 1) := by
    refine Finset.prod_induction _ (fun x : ℚ ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
    intro q hq
    exact one_le_mertensProd_factor_of_two_le (hQ' q (Finset.mem_sdiff.mp hq).1)
  have hQ0 : 0 ≤ mertensProd Q :=
    Finset.prod_nonneg fun q hq ↦
      (le_trans (by norm_num) (one_le_mertensProd_factor_of_two_le (hQ' q (hsub hq))))
  have hsplit : (∏ q ∈ Q' \ Q, (q : ℚ) / (q - 1)) * mertensProd Q = mertensProd Q' :=
    Finset.prod_sdiff hsub
  nlinarith
end Erdos274
