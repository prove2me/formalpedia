-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.pairJOnePColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:06.293246+00:00
-- url     : https://prove2.me/submissions/58db464b-7857-4637-af1d-0ac0647e3c39

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairJOnePColFrameIndex p ((pairSumEquiv n).symm i) =
      prefixEmb n (qBigJOneP p hpLast i) := by
  rcases h : (pairSumEquiv n).symm i with x | x
  · have hi : i = pairSumEquiv n (Sum.inl x) := by rw [← h]; simp
    subst i
    fin_cases x
    · have harg : pairSumEquiv n (Sum.inl ⟨0, by omega⟩) = (0 : Fin (n + 2)) := by
        apply Fin.ext
        simp [pairSumEquiv]
      rw [harg, qBigJOneP_zero]
      rfl
    · have harg : pairSumEquiv n (Sum.inl ⟨1, by omega⟩) = (1 : Fin (n + 2)) := by
        apply Fin.ext
        simp [pairSumEquiv]
      rw [harg, qBigJOneP_one p hp0 hpLast]
      apply Fin.ext
      rfl
  · have hi : i = pairSumEquiv n (Sum.inr x) := by rw [← h]; simp
    subst i
    have harg : pairSumEquiv n (Sum.inr x) = ⟨(x : Nat) + 2, by omega⟩ := by
      apply Fin.ext
      simp [pairSumEquiv]
    rw [harg, qBigJOneP_addTwo p hpLast]
    apply Fin.ext
    change ((p.succAbove ⟨(x : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat) =
      (((prefixPos p hpLast).succAbove x.succ : Fin (n + 2)) : Nat)
    by_cases hlt : x.succ.castSucc < prefixPos p hpLast
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have hfull : (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc < p := by
        exact hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hfull]
      rfl
    · have hle : prefixPos p hpLast ≤ x.succ.castSucc := le_of_not_gt hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have hfull : p ≤ (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc := by
        exact hle
      rw [Fin.succAbove_of_le_castSucc _ _ hfull]
      rfl
end ColomboGeneralK2.OddPlucker
