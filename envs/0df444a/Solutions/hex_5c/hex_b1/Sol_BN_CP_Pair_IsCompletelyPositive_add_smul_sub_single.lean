-- Prove2me | solution 1 for BN.CP.Pair.IsCompletelyPositive.add_smul_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:16:34.953691+00:00
-- url     : https://prove2.me/submissions/1326b767-d41e-41c3-9a5b-f75ed2d10df2

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_72.hex_e0.Thm_BN_CP_Pair_IsCompletelyPositive_sum
import Theorems.hex_d6.hex_db.Thm_BN_CP_Pair_exists_split_of_le_sum
import Theorems.hex_a3.hex_2e.Thm_BN_CP_Pair_isCompletelyPositive_vecMulVec_add_smul_sub_single
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) {i j : n} (hij : i ≠ j) {h : ℝ}
    (h0 : 0 ≤ h) (hle : h ≤ C i j) :
    IsCompletelyPositive (C + h • vecMulVec (e i - e j) (e i - e j)) := by
  obtain ⟨q, p, hp, rfl⟩ := hC
  have hCij : (∑ a, vecMulVec (p a) (p a)) i j = ∑ a, p a i * p a j := by
    simp [Matrix.sum_apply, vecMulVec_apply]
  rw [hCij] at hle
  have hbnd : ∀ a, 0 ≤ p a i * p a j := fun a => mul_nonneg (hp a i) (hp a j)
  obtain ⟨alloc, hnn, hbd, hsum⟩ :=
    exists_split_of_le_sum (fun a => p a i * p a j) h h0 hbnd hle
  have hdecomp :
      (∑ a, vecMulVec (p a) (p a)) + h • vecMulVec (e i - e j) (e i - e j) =
        ∑ a, (vecMulVec (p a) (p a) +
          alloc a • vecMulVec (e i - e j) (e i - e j)) := by
    rw [← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
  rw [hdecomp]
  exact IsCompletelyPositive.sum _ fun a =>
    isCompletelyPositive_vecMulVec_add_smul_sub_single (fun k => hp a k) hij (hnn a) (hbd a)
end IsCompletelyPositive
end BN
